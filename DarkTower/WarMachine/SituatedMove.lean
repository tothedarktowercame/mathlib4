import DarkTower.WarMachine.SituatedNoReturn
import DarkTower.WarMachine.SituatedChancesChoiceCore
import DarkTower.WarMachine.LifecycleCostLearning

/-! # One planned move

Complete SituatedFitRow.InHand from the current LifecycleClick actions,
the caller's full patterns and the saved notes. Scan in row and trail order.
For equal keys and matching notes take the first eligible supplied pattern.
The predicates can still differ (LifecycleClick.predicateMatters).
The list scan is executable given its tests. The existing actions and
EligibleIndex use classical decisions, including caller predicates in Prop.
This file does not turn those decisions into executable tests.

Use SituatedNextMove.choose at the full supplied length each time. A stop
is a return, with no scored move. The plan's hand-over is recorded as none,
last after additions. The hole trial lists attempts before stop. The order is provisional.
An operator row can also wait for a need. Preserve both causes.
An assumed need can permit an attempt, but cannot credit a filled row.
For a filled row list every unmet need, even an assumed one.
Only complete keys need a supplied pattern. A missing complete pattern ends the move even when other work is
available. A write is unscored. Several eligible writes take the first
in listed order and name no tie among writes.
-/
namespace DarkTower.WarMachine.SituatedMove
open LifecycleClick (Action ViewOn SavedOn VerdictOn actions delivered key heldFit)
open LifecycleFirstFit (Catalogue EligibleIndex)
open LifecyclePatternInput (FittedPattern)
open LifecycleHoleRows (Row)
open SituatedFitRow (InHand requests)
open scoped Classical

abbrev Name := String × (String × String)
variable {V : Type} [Fintype V] [DecidableEq V]
def name (p : FittedPattern V) : Name := (p.rowId,key p)
def naming : Action → Option Name
  | .typeHole id k => some (id,k)
  | _ => none

/-- Keep the first occurrence of every offered typing. -/
noncomputable def names (c : ViewOn V) (s : SavedOn V) :=
  ((SituatedNextMove.ordered c s).filterMap naming).reverse.dedup.reverse

def scan (test : Name → FittedPattern V → Bool) (ps : List (FittedPattern V)) :
    List Name → Name ⊕ Catalogue V
  | [] => .inr []
  | k::ks => match ps.find? (test k) with
    | none => .inl k
    | some p => match scan test ps ks with
      | .inl err => .inl err
      | .inr l => .inr ((p,.fits)::l)

noncomputable section
variable (c : ViewOn V) (s : SavedOn V) (ps : List (FittedPattern V))

theorem needed (k : Name) : k ∈ names c s ↔ Action.typeHole k.1 k.2 ∈ actions c s := by
  simp only [names,List.mem_reverse,List.mem_dedup,List.mem_filterMap]
  constructor
  · rintro ⟨a,mem,eq⟩
    cases a <;> simp [naming] at eq
    obtain ⟨rfl,rfl⟩ := eq
    rw [SituatedNextMove.mem_ordered] at mem
    rcases List.mem_append.mp mem with old|new
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr old)
    · obtain ⟨x,_,e⟩ := List.mem_map.mp new
      cases x <;> simp [SituatedNextMove.splitAction] at e
  · intro h
    exact ⟨_,SituatedNextMove.covers c s h (by simp),rfl⟩

def matchesFit (k : Name) (p : FittedPattern V) :=
  name p = k ∧ (∃ q, heldFit c s p.rowId p q ∧ LifecycleClick.missing s p.rowId p = ∅) ∧
  ∃ r, EligibleIndex c.text s.mission (LifecycleClick.judgments s.trail)
    (LifecycleClick.single p) (LifecycleClick.only p) r

def test (k : Name) (p : FittedPattern V) := decide (matchesFit c s k p)
def catalogue := scan (test c s) ps (names c s)

theorem scanned (ks : List Name) (l : Catalogue V) (h : scan (test c s) ps ks = .inr l) :
    l.map (fun e => name e.1) = ks ∧
    ∀ e ∈ l, e.2 = .fits ∧ e.1 ∈ ps ∧ matchesFit c s (name e.1) e.1 := by
  induction ks generalizing l with
  | nil => cases h; simp
  | cons k ks ih =>
    rw [scan] at h
    cases f : ps.find? (test c s k) with
    | none => simp [f] at h
    | some p =>
      rw [f] at h
      cases g : scan (test c s) ps ks with
      | inl => simp [g] at h
      | inr rest =>
        simp only [g,Sum.inr.injEq] at h
        subst l
        obtain ⟨eq,ok⟩ := ih _ g
        have m : matchesFit c s k p := of_decide_eq_true (List.find?_some (p := test c s k) f)
        refine ⟨by simp [eq,m.1],fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl|he
        · exact ⟨rfl,List.mem_of_find?_eq_some f,by rw [m.1]; exact m⟩
        · exact ok e he

theorem absent (ks : List Name) (k : Name) (h : scan (test c s) ps ks = .inl k) :
    k ∈ ks ∧ ∀ p ∈ ps, ¬ matchesFit c s k p := by
  induction ks with
  | nil => cases h
  | cons a ks ih =>
    rw [scan] at h
    cases f : ps.find? (test c s a) with
    | none =>
      simp only [f,Sum.inl.injEq] at h
      subst a
      exact ⟨List.mem_cons_self,fun p hp m => List.find?_eq_none.mp f p hp (decide_eq_true m)⟩
    | some p =>
      rw [f] at h
      cases g : scan (test c s) ps ks with
      | inr => simp [g] at h
      | inl j =>
        simp only [g,Sum.inl.injEq] at h
        subst j
        exact ⟨List.mem_cons_of_mem _ (ih g).1,(ih g).2⟩

theorem missing (k : Name) (h : catalogue c s ps = .inl k) :
    Action.typeHole k.1 k.2 ∈ actions c s ∧ ∀ p ∈ ps, ¬ matchesFit c s k p :=
  ⟨(needed c s k).mp (absent c s ps _ _ h).1,(absent c s ps _ _ h).2⟩

theorem inHand (l : Catalogue V) (h : catalogue c s ps = .inr l) : InHand c l s := by
  obtain ⟨namesEq,ok⟩ := scanned c s ps _ _ h
  have item (i : LifecycleFirstFit.Index l) := ok _ (List.get_mem l i)
  refine ⟨?_,?_,fun i => (item i).2.2.2.1,?_⟩
  · intro i
    obtain ⟨r,e⟩ := (item i).2.2.2.2
    have mem : name (l.get i).1 ∈ names c s :=
      namesEq ▸ List.mem_map.mpr ⟨_,List.get_mem l i,rfl⟩
    refine ⟨r,LifecycleFirstFit.transfer e (Prod.ext rfl (item i).1),?_⟩
    rw [e.fit.2.2.1.2.1]
    exact (needed _ _ _).mp mem
  · intro id k a
    have mem := (needed c s (id,k)).mpr a
    rw [← namesEq] at mem
    obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
    exact ⟨i,(Prod.mk.inj eq).1,(Prod.mk.inj eq).2⟩
  · intro i j eq
    have nd : (l.map (fun e => name e.1)).Nodup := by
      rw [namesEq,names,List.nodup_reverse]
      exact List.nodup_dedup _
    exact Fin.ext (nd.getElem_inj_iff (hi := by simp [i.isLt]) (hj := by simp [j.isLt])
      |>.mp (by rw [List.getElem_map,List.getElem_map]; exact eq))

theorem scanPerm (qs : List (FittedPattern V)) (perm : ps.Perm qs)
    (unique : (ps.map name).Nodup) (ks : List Name) :
    scan (test c s) ps ks = scan (test c s) qs ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have same : ps.find? (test c s k) = qs.find? (test c s k) := by
      cases a : ps.find? (test c s k) with
      | none => exact (List.find?_eq_none.mpr fun p hp => List.find?_eq_none.mp a p (perm.mem_iff.mpr hp)).symm
      | some p =>
        cases b : qs.find? (test c s k) with
        | none => exact (List.find?_eq_none.mp b p (perm.mem_iff.mp (List.mem_of_find?_eq_some a))
            (List.find?_some a)).elim
        | some u =>
          have eq : name p = name u :=
            (of_decide_eq_true (List.find?_some (p := test c s k) a) : matchesFit c s k p).1.trans
              (of_decide_eq_true (List.find?_some (p := test c s k) b) : matchesFit c s k u).1.symm
          obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_of_find?_eq_some a)
          obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (perm.mem_iff.mpr (List.mem_of_find?_eq_some b))
          have ij : i = j := Fin.ext (unique.getElem_inj_iff (hi := by simp [i.isLt])
            (hj := by simp [j.isLt]) |>.mp (by rw [List.getElem_map,List.getElem_map]; exact eq))
          rw [ij]
    rw [scan,scan,same,ih]

open LifecycleClick (Cause)

open LifecycleClick (settled canFill met assumed waitingNeed)
open LifecycleHoleWork (CanWork)
open SituatedHandOver (beats attempts)

def lackingList (s : SavedOn V) (r : Row) :=
  LifecycleSplit.parentStatement s r = none ∧ ∃ c : ViewOn V, LifecycleClick.maySplit c s r

/-- Include the text hash with the words, so an earlier answer stays
attributable even after the row is read against a new text. -/
def given (s : SavedOn V) (r : Row) : List Cause :=
  s.trail.filterMap fun
    | .noAnswer kind id hash who words =>
      if id = r.hole.id then some (.noAnswer kind hash who words) else none
    | _ => none

def why (s : SavedOn V) (r : Row) (fill : Option (String → ℚ) := none) : List Cause :=
  let wins : Prop := match fill with
    | none => beats s r.hole.id
    | some prior => LifecycleClick.liveWins s.current (prior r.hole.id)
  given s r ++
  (if lackingList s r then [.noJudgedList] else []) ++
  (if r.hole.resolver = .operator then [.operator] else []) ++
  ((r.needs.getD []).filter fun i => decide (¬ met s i ∧ (i ∉ assumed s r ∨ LifecycleHoleContext.Filled r))).map Cause.waiting ++
  (if canFill s r r.hole.id ∧ ¬ wins then [.notBetter] else []) ++
  (if r.hole.resolver ≠ .operator ∧ ¬ waitingNeed s r ∧ ¬ LifecycleHoleContext.Filled r ∧ ¬ canFill s r r.hole.id ∧
    ¬ CanWork s.mission.rows r (.typeHole r.hole.id "") then [.nothingToAsk] else [])

def reasons (s : SavedOn V) (fill : Option (String → ℚ) := none) :=
  (s.mission.rows.filter fun r => decide (r.scope = .inScope ∧ ¬ settled s r)).map
    fun r => (r.hole.id,why s r fill)

def reasonsFor (s : SavedOn V) {l : Catalogue V}
    (chances : Option (SituatedChancesChoice.Chances l)) :=
  reasons s (chances.map fun ch => (SituatedChancesChoice.onSave l s ch).fill)

@[simp] theorem reasonsForNone (s : SavedOn V) (l : Catalogue V) :
    reasonsFor s (none : Option (SituatedChancesChoice.Chances l)) = reasons s := rfl

theorem reasonsForToday (s : SavedOn V) (l : Catalogue V) :
    reasonsFor s (some (SituatedChancesChoice.today l s)) = reasons s := by
  simp only [reasonsFor, Option.map_some, SituatedChancesChoice.onSave_today, reasons]
  apply List.map_congr_left
  intro r _
  rfl

def trueOf (s : SavedOn V) (r : Row) : Cause → Prop
  | .noAnswer kind hash who words => LifecycleClick.EntryOn.noAnswer kind r.hole.id hash who words ∈ s.trail
  | .operator => r.hole.resolver = .operator
  | .waiting i => i ∈ r.needs.getD [] ∧ ¬ met s i ∧ (i ∉ assumed s r ∨ LifecycleHoleContext.Filled r)
  | .notBetter => canFill s r r.hole.id ∧ ¬ beats s r.hole.id
  | .noJudgedList => lackingList s r
  | .purpose _ => False
  | .nothingToAsk => r.hole.resolver ≠ .operator ∧ ¬ waitingNeed s r ∧ ¬ LifecycleHoleContext.Filled r ∧
      ¬ canFill s r r.hole.id ∧ ¬ CanWork s.mission.rows r (.typeHole r.hole.id "")

theorem trueWhy (r : Row) (d : Cause) : d ∈ why s r ↔ trueOf s r d := by
  have mem : d ∈ given s r ↔ ∃ k hash who words, d = .noAnswer k hash who words ∧
      LifecycleClick.EntryOn.noAnswer k r.hole.id hash who words ∈ s.trail := by
    constructor
    · intro m
      obtain ⟨e,he,h⟩ := List.mem_filterMap.mp m
      cases e <;> try contradiction
      dsimp only at h
      split at h
      · rename_i eq
        subst_vars
        exact ⟨_,_,_,_,(Option.some.inj h).symm,he⟩
      · contradiction
    · rintro ⟨k,hash,who,words,rfl,he⟩
      exact List.mem_filterMap.mpr ⟨_,he,by simp⟩
  cases d <;> simp [why,mem,trueOf]

theorem openRows (id : String) (ds : List Cause) :
    (id,ds) ∈ reasons s ↔ ∃ r ∈ s.mission.rows, r.scope = .inScope ∧ ¬ settled s r ∧
      r.hole.id = id ∧ why s r = ds := by simp [reasons,and_assoc]

open SituatedNextMove (ordered first holeTies winners additions handOver writes)
variable {T : ℕ} (ht : 2 ≤ T) {l : Catalogue V}

theorem noWork (hand : InHand c l s) (h : SituatedNextMove.choose c l s ht hand = .stop)
    (r : Row) (openRow : ¬ settled s r) :
    (¬ CanWork s.mission.rows r (.typeHole r.hole.id "") ∨ LifecycleClick.closed s r.hole.id c.textHash .write) ∧
    (canFill s r r.hole.id → ¬ beats s r.hole.id) := by
  obtain ⟨empty,noReq⟩ := SituatedNoReturn.stopOnly ht c l s hand h
  obtain ⟨only,idle⟩ := SituatedNextMove.returns c l s ht hand h
  have work : ¬ ∃ a ∈ actions c s, (∃ i, a = .fitRow i) ∨ ∃ i k, a = .typeHole i k := by
    rintro ⟨a,mem,⟨id,rfl⟩|⟨id,k,rfl⟩⟩
    · have req := (SituatedFitRow.offered c s id).mpr mem
      simp [noReq] at req
    · obtain ⟨i,_⟩ := hand.2.1 id k mem
      rw [empty] at i
      exact Fin.elim0 i
  have noWrite (id : String) : Action.writePattern id ∉ actions c s := by
    intro mem
    have wh : handOver c s = .stop := by
      unfold SituatedNextMove.choose at h
      split at h
      · contradiction
      have eq : additions c l s ht hand = ∅ := by simp [additions,only]
      rw [eq,show first (ordered c s) ∅ = none from List.find?_eq_none.mpr (by simp)] at h
      exact h
    have wm : Action.writePattern id ∈ writes c s := by rw [writes,if_neg work]; exact Finset.mem_filter.mpr ⟨mem,id,rfl⟩
    have hit := SituatedNextMove.covers c s mem (by simp)
    unfold handOver at wh
    dsimp only at wh
    split at wh
    · cases e : first (ordered c s) (writes c s) with
      | none => exact SituatedNextMove.firstMiss e hit wm
      | some a =>
        rw [e] at wh
        have m := SituatedNextMove.member e
        rw [writes,if_neg work,show a = .stop from wh] at m
        simp at m
    · contradiction
  constructor
  · by_cases closed : LifecycleClick.closed s r.hole.id c.textHash .write
    · exact .inr closed
    left
    intro w
    have each (a : Action) (mem : a ∈ LifecycleClick.offer c s r) : a ∈ actions c s := by
      simp only [actions,LifecycleClick.menu,Finset.mem_insert,List.mem_toFinset,List.mem_flatMap]
      exact .inr ⟨r,w.1.1,by simp [openRow,w,mem]⟩
    cases e : LifecycleClick.typingKeys c s r with
    | nil =>
      cases f : LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse
      · exact work ⟨_,each (.fitRow r.hole.id) (by simp [-LifecycleClick.closed,(LifecycleClick.typingKeysEmpty c s r).mp e,f,closed]),.inl ⟨_,rfl⟩⟩
      · exact noWrite r.hole.id (each (.writePattern r.hole.id) (by simp [-LifecycleClick.closed,(LifecycleClick.typingKeysEmpty c s r).mp e,f,closed]))
    | cons k ks =>
      exact work ⟨_,each (.typeHole r.hole.id k) (by simp [e]),.inr ⟨_,k,rfl⟩⟩
  · intro fill win
    have mem : Action.attemptFill r.hole.id ∈ actions c s := by
      simp only [actions,LifecycleClick.menu,Finset.mem_insert,List.mem_toFinset,List.mem_flatMap]
      exact .inr ⟨r,fill.1.1,by simp [openRow,fill]⟩
    have a := (SituatedHandOver.offered c s _).mpr ⟨mem,win⟩
    simp [idle] at a

theorem explained (hand : InHand c l s) (h : SituatedNextMove.choose c l s ht hand = .stop)
    (r : Row) (openRow : ¬ settled s r) : why s r ≠ [] := by
  obtain ⟨ask,fill⟩ := noWork c s ht hand h r openRow
  rcases ask with ask|⟨who,words,mem⟩
  case inr => exact List.ne_nil_of_mem ((trueWhy s r (.noAnswer .write c.textHash who words)).mpr mem)
  by_cases op : r.hole.resolver = .operator
  · exact List.ne_nil_of_mem ((trueWhy s r .operator).mpr op)
  by_cases filled : LifecycleHoleContext.Filled r
  · have missing : ∃ i ∈ r.needs.getD [], ¬ met s i := by
      by_contra! ready
      exact openRow (LifecycleClick.filledDone s r filled ready)
    obtain ⟨i,hi,miss⟩ := missing
    exact List.ne_nil_of_mem ((trueWhy s r (.waiting i)).mpr ⟨hi,miss,.inr filled⟩)
  by_cases wait : waitingNeed s r
  · obtain ⟨i,hi,miss,unassumed⟩ := wait
    exact List.ne_nil_of_mem ((trueWhy s r (.waiting i)).mpr ⟨hi,miss,.inl unassumed⟩)
  by_cases f : canFill s r r.hole.id
  · exact List.ne_nil_of_mem ((trueWhy s r .notBetter).mpr ⟨f,fill f⟩)
  · exact List.ne_nil_of_mem ((trueWhy s r .nothingToAsk).mpr ⟨op,wait,filled,f,ask⟩)

inductive Result where
  | heldAlready
  | missingPattern (row : String) (key : String × String)
  | returned (openRows : List (String × List Cause))
  | act (action : Action) (planTies : List (Option Action)) (holeTies : List Action)
  deriving DecidableEq

def ties {X : Type} [DecidableEq X] (xs : List X) (best : Finset X) :=
  let tied := (xs.filter fun a => decide (a ∈ best)).reverse.dedup.reverse
  if 1 < tied.length then tied else []

def move (hand : InHand c l s)
    (chances : Option (SituatedChancesChoice.Chances l) := none) : Result :=
  let best := (chances.map fun ch => SituatedChancesChoice.winners c l s ch ht).getD
    (winners c l s ht hand)
  let a := match chances with
    | none => SituatedNextMove.choose c l s ht hand
    | some ch => SituatedChancesChoice.chooseFrom c s best (SituatedChancesChoice.handOver c l s ch)
  let add := SituatedChancesChoice.additions best
  let holes := (chances.map fun ch => SituatedChancesChoice.holeTies c l s ch).getD (holeTies c s)
  if a = .stop then .returned (reasonsFor s chances) else
  .act a (ties ((ordered c s).map some ++ [none]) best)
    (if first (ordered c s) add = none then ties (ordered c s ++ [.stop]) holes else [])

/-- The absent reading exposes the original equation for the worked examples. -/
theorem moveDefault (hand : InHand c l s) :
    move c s ht hand =
      let a := SituatedNextMove.choose c l s ht hand
      if a = .stop then .returned (reasons s) else
        .act a (ties ((ordered c s).map some ++ [none]) (winners c l s ht hand))
          (if first (ordered c s) (additions c l s ht hand) = none then
            ties (ordered c s ++ [.stop]) (holeTies c s) else []) := rfl

theorem moveAtToday (hand : InHand c l s) :
    move c s ht hand (some (SituatedChancesChoice.today l s)) = move c s ht hand := by
  obtain ⟨w,h,f,_⟩ := SituatedChancesChoice.asToday c l s ht hand
  simp only [move, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none,
    w,h,f,reasonsForToday,reasonsForNone]
  have eq : SituatedChancesChoice.chooseFrom c s (winners c l s ht hand)
      (SituatedNextMove.handOver c s) = SituatedNextMove.choose c l s ht hand := rfl
  rw [eq]

def finish (x : Name ⊕ Catalogue V) (ok : ∀ l, x = .inr l → InHand c l s)
    (chances : Option (SituatedChancesChoice.Source V) := none) : Result :=
  match x with
  | .inl k => .missingPattern k.1 k.2
  | .inr l => move c s ht (ok l rfl) (chances.map (fun read => read l))

def decideMove (chances : Option (SituatedChancesChoice.Source V) := none) : Result :=
  if delivered s then .heldAlready else finish c s ht (catalogue c s ps) (inHand c s ps) chances

theorem decideMoveAtToday :
    decideMove c s ps ht (some (fun l => SituatedChancesChoice.today l s)) =
      decideMove c s ps ht := by
  unfold decideMove
  split
  · rfl
  unfold finish
  split
  · rfl
  exact moveAtToday c s ht _

theorem finishEq {x y : Name ⊕ Catalogue V} (eq : x = y)
    (f : ∀ l, x = .inr l → InHand c l s) (g : ∀ l, y = .inr l → InHand c l s) :
    finish c s ht x f = finish c s ht y g := by subst y; rfl

theorem held (h : delivered s = true) : decideMove c s ps ht = .heldAlready := by
  simp [decideMove,h]

theorem missingResult (id : String) (k : String × String)
    (h : decideMove c s ps ht = .missingPattern id k) :
    Action.typeHole id k ∈ actions c s ∧ ∀ p ∈ ps, ¬ matchesFit c s (id,k) p := by
  unfold decideMove at h
  split at h
  · contradiction
  unfold finish at h
  split at h
  · rename_i pair _ eq _
    cases h
    exact missing _ _ _ pair eq
  · simp only [move, Option.map_none, Option.getD_none, reasonsFor] at h
    split at h <;> contradiction

theorem heldGoals (h : ∀ r ∈ s.mission.rows, r.scope = .inScope →
    (s.mission.wantOf r.hole.id).Nonempty ∧ s.mission.wantOf r.hole.id ⊆
      (LifecycleFirstFit.facts s.mission).holds) :
    decideMove c s ps ht = .heldAlready := by
  apply held
  exact List.all_eq_true.mpr fun r hr => decide_eq_true fun scope => .inr (h r hr scope)

theorem resolved (h : delivered s = false) (ok : catalogue c s ps = .inr l) :
    decideMove c s ps ht = move c s ht (inHand c s ps l ok) := by
  rw [decideMove, if_neg (by simp [h])]
  exact finishEq c s ht ok _ (fun _ e => by cases e; exact inHand c s ps l ok)

theorem permuted (qs : List (FittedPattern V)) (perm : ps.Perm qs)
    (unique : (ps.map name).Nodup) : decideMove c s ps ht = decideMove c s qs ht := by
  have eq : catalogue c s ps = catalogue c s qs := scanPerm c s ps qs perm unique _
  unfold decideMove
  split
  · rfl
  · congr 1

theorem chosenOffered (hand : InHand c l s) (openRow : delivered s = false) :
    SituatedNextMove.choose c l s ht hand ∈ SituatedNextMove.planMenu c s := by
  unfold SituatedNextMove.choose
  rw [if_neg (by simp [openRow])]
  cases e : first (ordered c s) (additions c l s ht hand) with
  | none => exact Finset.mem_union_left _ (SituatedNextMove.handOffered c s)
  | some a =>
    exact SituatedNextMove.planOffered _ _ _ _ hand
      ((SituatedNextMove.addition _ _ _ _ hand a).mp (SituatedNextMove.member e))

theorem offered (a : Action) (p : List (Option Action)) (b : List Action)
    (h : decideMove c s ps ht = .act a p b) : a ≠ .stop ∧ a ∈ SituatedNextMove.planMenu c s := by
  unfold decideMove at h
  split at h
  · contradiction
  · rename_i d
    unfold finish at h
    split at h
    · contradiction
    · rename_i l eq
      simp only [move, Option.map_none, Option.getD_none, reasonsFor] at h
      split at h
      · contradiction
      · cases h
        exact ⟨by assumption,chosenOffered c s ht _ (by simpa using d)⟩

theorem returned (ds : List (String × List Cause)) (h : decideMove c s ps ht = .returned ds) :
    names c s = [] ∧ requests c s = ∅ ∧ attempts c s = ∅ ∧ ds = reasons s ∧
    ∀ r ∈ s.mission.rows, r.scope = .inScope → ¬ settled s r →
      (r.hole.id,why s r) ∈ ds ∧ why s r ≠ [] ∧ ∀ d ∈ why s r, trueOf s r d := by
  unfold decideMove at h
  split at h
  · contradiction
  unfold finish at h
  split at h
  · contradiction
  · rename_i l _ eq _
    simp only [move, Option.map_none, Option.getD_none, reasonsFor] at h
    split at h
    · rename_i stop
      cases h
      let hand := inHand c s ps l eq
      obtain ⟨empty,req⟩ := SituatedNoReturn.stopOnly ht c l s hand stop
      have namesEq := (scanned c s ps _ _ eq).1
      refine ⟨by rw [← namesEq,empty]; rfl,req,(SituatedNextMove.returns c l s ht hand stop).2,
        rfl,fun r hr scope openRow => ?_⟩
      exact ⟨(openRows _ _ _).mpr ⟨r,hr,scope,openRow,rfl,rfl⟩,
        explained c s ht hand stop r openRow,fun d hd => (trueWhy _ _ _).mp hd⟩
    · contradiction

def step (a : Action) (v : VerdictOn V) (attempt : Option (String → ℚ) := none) : SavedOn V × ViewOn V :=
  (LifecycleClick.apply c s a v attempt,
    LifecycleClick.publish c s a v)

theorem sameStep (a : Action) (v : VerdictOn V) (eq : a = LifecycleClick.choose c s) :
    step c s a v = (LifecycleClick.click c s v,LifecycleClick.next c s v) := by rw [eq]; rfl

theorem singleAction (a : Action) (openRow : delivered s = false)
    (one : SituatedNextMove.planMenu c s = {a,.stop})
    (full : ∀ k ∈ names c s, ∃ p ∈ ps, matchesFit c s k p)
    (work : names c s ≠ [] ∨ requests c s ≠ ∅ ∨ attempts c s ≠ ∅) :
    ∃ p b, decideMove c s ps ht = .act a p b := by
  cases eq : catalogue c s ps with
  | inl k =>
    obtain ⟨mem,miss⟩ := absent c s ps _ _ eq
    obtain ⟨p,hp,m⟩ := full k mem
    exact (miss p hp m).elim
  | inr l =>
    let hand := inHand c s ps l eq
    have ne : SituatedNextMove.choose c l s ht hand ≠ .stop := by
      intro stop
      obtain ⟨nil,req⟩ := SituatedNoReturn.stopOnly ht c l s hand stop
      have namesEq := (scanned c s ps _ _ eq).1
      rw [nil] at namesEq
      exact work.elim (fun h => h namesEq.symm) fun h =>
        h.elim (fun h => h req) fun h => h (SituatedNextMove.returns c l s ht hand stop).2
    rw [resolved c s ps ht openRow eq]
    have mem := chosenOffered c s ht hand openRow
    rw [one] at mem
    have win : SituatedNextMove.choose c l s ht hand = a := by simpa [ne] using mem
    unfold move
    dsimp only
    rw [if_neg ne,win]
    exact ⟨_,_,rfl⟩

theorem returning (h : InHand c [] s) (openRow : delivered s = false)
    (menu : actions c s = {Action.stop} ∨ ∃ i, actions c s = {.attemptFill i,.stop})
    (idle : ∀ a ∈ actions c s, a ≠ .stop → a ∉ holeTies c s ∧ a ∉ writes c s) (plain : SituatedNextMove.extra c s = []) :
    move c s ht h = .returned (reasons s) := by
  have empty : additions c [] s ht h = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a mem
    have win := (SituatedNextMove.addition _ _ _ _ h a).mp mem
    have offered := SituatedNextMove.planOffered _ _ _ _ h win
    rw [SituatedNextMove.ordinaryMenu _ _ plain] at offered
    rcases SituatedNextMove.planKind _ _ _ _ h win plain with ⟨i,rfl⟩|⟨i,rfl⟩
    · rcases menu with m|⟨j,m⟩ <;> simp [m] at offered
    · exact Fin.elim0 i
  have miss (a) (ha : a ∈ ordered c s) : a ≠ .stop ∧ a ∈ actions c s := by
    refine ⟨?_,SituatedNextMove.ordinaryOnly _ _ plain ha⟩
    rintro rfl
    simp [ordered,LifecycleClick.offer,plain] at ha
    obtain ⟨r,_,m⟩ := ha
    split_ifs at m <;> simp at m
  have firstNone (w : Finset Action) (off : ∀ a ∈ ordered c s, a ∉ w) :
      first (ordered c s) w = none := List.find?_eq_none.mpr fun a ha => by simp [off a ha]
  have stop : SituatedNextMove.choose c [] s ht h = .stop := by
    unfold SituatedNextMove.choose handOver
    dsimp only
    rw [if_neg (by simp [openRow]),empty,firstNone _ (by simp),
      firstNone _ (fun a ha => (idle a (miss a ha).2 (miss a ha).1).1),
      firstNone _ (fun a ha => (idle a (miss a ha).2 (miss a ha).1).2)]
    rfl
  simp [move,stop,reasonsFor]

namespace Example
open LifecycleClick (seen pattern fitReply proposal fitted second evidence resume run_two)
open LifecycleStart (StartInput row start)

variable (x : StartInput) (q : String) {T : ℕ} (ht : 2 ≤ T)
def v := seen x
def initial := resume x none
def supplied := [pattern x]

theorem fresh : ∃ p b, decideMove (v x) (initial x) (supplied x) ht = .act (.fitRow "initial") p b := by
  have menu : actions (v x) (initial x) = {.fitRow "initial",.stop} :=
    (LifecycleClick.freshMenu _ _ _).trans (Finset.pair_comm _ _)
  apply singleAction _ _ _ _ _ (show delivered (initial x) = false from LifecycleClick.freshOpen x ())
    ((SituatedNextMove.ordinaryMenu _ _ (SituatedNextMove.noExtra _ _ (fun r _ => LifecycleSplit.noEarlyAsk _ _ _ _))).trans menu)
  · intro k hk
    have m := (needed _ _ _).mp hk
    rcases k with ⟨id,k⟩
    simp [menu] at m
  · right; left
    intro h
    have req := (SituatedFitRow.offered (v x) (initial x) "initial").mpr (by simp [menu])
    rw [h] at req
    exact Finset.notMem_empty _ req

theorem afterFit : ∃ p b, decideMove (v x) (fitted x q) (supplied x) ht =
    .act (.typeHole "initial" (key (pattern x))) p b := by
  have hand := SituatedNextMove.Example.oneInHand x q
  have menu : actions (v x) (fitted x q) = {.typeHole "initial" (key (pattern x)),.stop} := by
    rw [LifecycleClick.fittedOne]
    let t : List LifecycleClick.Entry := [.fitted (LifecycleClick.note (pattern x) q) .fits (some ∅)]
    have ok := LifecycleClick.eligible x t (by simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments,t])
    have held : heldFit (seen x) (LifecycleClick.state x .untyped (1/2) t) "initial" (pattern x) q :=
      ⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys]⟩,by simp [LifecycleClick.state,t,seen,LifecycleClick.samples],by simp [LifecycleClick.refused,LifecycleClick.state,t]⟩
    have single : LifecycleClick.offer (seen x) (LifecycleClick.state x .untyped (1/2) t) (row x) =
        [.typeHole "initial" (key (pattern x))] := by
      have one := LifecycleClick.lastFit (seen x) (s := LifecycleClick.state x .untyped (1/2) t)
        (r := row x) held ok [] rfl (by simp)
      have full := LifecycleClick.fullFit _ (s := LifecycleClick.state x .untyped (1/2) t) (r := row x)
        held ok (by rw [LifecycleClick.missing,Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_univ _)
      rw [LifecycleClick.offer,LifecycleClick.oneKey _ _ _ _ one full,if_pos full]; rfl
    have noFill : ¬ canFill (LifecycleClick.state x .untyped (1/2) t) (row x) (row x).hole.id := by
      intro h
      obtain ⟨_,eq⟩ := h.2.2.2.1
      cases eq
    simp only [actions,LifecycleClick.menu]
    rw [show (LifecycleClick.state x .untyped (1/2) t).mission.rows = [row x] from rfl]
    simp only [List.flatMap_cons,List.flatMap_nil]
    rw [if_neg noFill]
    simp [settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,
      row,start,CanWork,LifecycleHoleRows.Available] at single ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) single).trans (Finset.pair_comm _ _)
  have openRow : delivered (fitted x q) = false := by rw [LifecycleClick.fittedOne]; exact LifecycleClick.freshOpen x ()
  have plain : SituatedNextMove.extra (v x) (fitted x q) = [] := by
    apply SituatedNextMove.noTextList
    rw [LifecycleClick.fittedOne]
    simp [LifecycleClick.workerReady,LifecycleClick.canFill,LifecycleStart.row,LifecycleSplit.parentStatement,LifecycleClick.state]
  apply singleAction _ _ _ _ _ openRow ((SituatedNextMove.ordinaryMenu _ _ plain).trans menu)
  · intro k hk
    have m := (needed _ _ _).mp hk
    simp [menu] at m
    obtain ⟨id,b⟩ := k
    simp at m
    obtain ⟨rfl,rfl⟩ := m
    exact ⟨pattern x,by simp [supplied],rfl,hand.2.2.1 ⟨0,by simp [LifecycleClick.catalogue,LifecycleClick.single]⟩,
      (hand.1 ⟨0,by simp [LifecycleClick.catalogue,LifecycleClick.single]⟩).choose,
      (hand.1 ⟨0,by simp [LifecycleClick.catalogue,LifecycleClick.single]⟩).choose_spec.1⟩
  · left
    intro h
    have m := (needed (v x) (fitted x q) ("initial", key (pattern x))).mpr (by simp [menu])
    simp [h] at m

theorem typedMenu (b : ℚ) (t : List LifecycleClick.Entry) :
    actions (v x) (LifecycleClick.state x (.typed q) b t) = {.attemptFill "initial",.stop} := by
  simp [actions,LifecycleClick.menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,row,start,
    CanWork,canFill,LifecycleHoleRows.Available]
  exact Finset.pair_comm _ _

theorem afterTyping : ∃ p b, decideMove (v x) (LifecycleClick.first x q) (supplied x) ht =
    .act (.attemptFill "initial") p b := by
  have run := run_two x q
  have menu : actions (v x) (LifecycleClick.first x q) = {.attemptFill "initial",.stop} := by
    rw [run.2.1]; exact typedMenu _ _ _ _
  have plain : SituatedNextMove.extra (v x) (LifecycleClick.first x q) = [] := by
    apply SituatedNextMove.noExtra
    intro r hr
    rw [run.2.1] at hr ⊢
    apply SituatedNextMove.singleFact
    · simp [LifecycleClick.state] at hr
      subst r
      simp [LifecycleClick.reported,LifecycleClick.workerHistory,LifecycleClick.state,LifecycleClick.judge,
        LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,row,start]
    · simp [LifecycleClick.state] at hr; subst r; exact .inl (by simp)
  apply singleAction _ _ _ _ _ run.2.2.2.1 ((SituatedNextMove.ordinaryMenu _ _ plain).trans menu)
  · intro k hk
    have m := (needed _ _ _).mp hk
    rcases k with ⟨id,k⟩
    simp [menu] at m
  · right; right
    have mem := SituatedHandOver.halfIn (v x) (LifecycleClick.first x q) "initial" (by simp [menu])
      (by rw [run.2.1]; rfl) (by rw [run.2.1]; rfl)
    exact fun h => by simp [h] at mem

theorem passed : decideMove (v x) (second x q) (supplied x) ht = .heldAlready :=
  held _ _ _ _ (run_two x q).2.2.2.2.2.2

def bad := LifecycleClick.click (v x) (LifecycleClick.first x q) (.fill q (evidence .recordedMismatch))

theorem lowPlanAt (current : Option LifecyclePreferenceTable.Readout)
    (plain : current.bind (·.chances) = none) (worse : LifecycleCostLearning.score (current.getD LifecyclePreferenceTable.startReadout).costs .stop
       LifecycleFirstStep.Defaults.provisional.adequacy .returnToOperator (current.getD LifecyclePreferenceTable.startReadout).preference <
      LifecycleCostLearning.score (current.getD LifecyclePreferenceTable.startReadout).costs .attemptFill (1/10) .attempt (current.getD LifecyclePreferenceTable.startReadout).preference) (trail : List LifecycleClick.Entry) (ps : List (FittedPattern Unit))
    (clear : given ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) (row x) = [])
    (quiet : ∀ r ∈ ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}).mission.rows,
      ¬ LifecycleClick.reported (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) r) :
    decideMove (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) ps ht =
      .returned [("initial",[.notBetter])] := by
  have menu : actions (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) = {.attemptFill "initial",.stop} := by
    simp [actions,LifecycleClick.menu,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,row,start,
      CanWork,canFill,LifecycleHoleRows.Available]
    exact Finset.pair_comm _ _
  have low : LifecycleClick.prior ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) (.attemptFill "initial") = 1/10 := by
    rw [LifecycleClick.priorWithoutReading
      ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) _ plain]
    rfl
  have stop : ¬ beats ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) "initial" := by
    rw [beats,LifecycleClick.beats,low]
    cases current with
    | none => exact LifecycleClick.losesRetry
    | some _ => exact not_lt_of_ge worse.le
  have out : delivered ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) = false := by
    simp [delivered,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,row,start]
  have no : names (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) = [] :=
    by cases e : names (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) with
       | nil => rfl
       | cons k ks => have m := (needed _ _ k).mp (by rw [e]; simp); rcases k with ⟨id,k⟩; rw [menu] at m; simp at m
  have table : catalogue (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) ps = .inr [] := by rw [catalogue,no]; rfl
  rw [resolved _ _ _ _ out table]
  have whyBad : reasons ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) = [("initial",[.notBetter])] := by
    simp [LifecycleClick.state,row,start] at stop
    simp [given,LifecycleClick.state,row,start] at clear
    simp [reasons,why,given,lackingList,LifecycleClick.maySplit,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff,LifecycleClick.state,row,start,CanWork,canFill,
      LifecycleHoleRows.Available,waitingNeed,stop]
    exact clear
  rw [← whyBad]
  have noWork : ∀ a ∈ actions (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}), a ≠ .stop →
      a ∉ holeTies (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) ∧ a ∉ writes (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current}) := by
    intro a ha ne
    rw [menu] at ha
    have eq : a = .attemptFill "initial" := by simpa [ne] using ha
    subst a
    refine ⟨?_,by unfold writes; split <;> simp⟩
    intro mem
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp mem
    let idle := (⟨Action.stop,SituatedNextMove.idle (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current})⟩ :
      ↥(SituatedNextMove.holeMenu (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current})))
    have least := (Finset.mem_filter.mp hu).2 idle
    rw [SituatedNextMove.sameScore,SituatedNextMove.sameScore] at least
    rw [show (⟨idle.val,(Finset.mem_filter.mp idle.property).1⟩ : LifecycleClick.Work (v x) ({LifecycleClick.state x (.typed q) (1/10) trail with current := current})) =
      LifecycleClick.idle _ _ from Subtype.ext rfl] at least
    have value : u.val = .attemptFill "initial" := eq
    simp only [LifecycleClick.holeScore,value,low] at least
    exact (not_le_of_gt worse) least
  exact returning _ _ _ _ out (.inr ⟨_,menu⟩) noWork (by
    apply SituatedNextMove.noExtra
    intro r hr
    exact SituatedNextMove.singleFact _ _ _ (quiet r hr) (by simp [LifecycleClick.state] at hr; subst r; exact .inl (by simp)))

theorem lowPlan (trail : List LifecycleClick.Entry) (ps : List (FittedPattern Unit))
    (clear : given (LifecycleClick.state x (.typed q) (1/10) trail) (row x) = [])
    (quiet : ∀ r ∈ (LifecycleClick.state x (.typed q) (1/10) trail).mission.rows,
      ¬ LifecycleClick.reported (v x) (LifecycleClick.state x (.typed q) (1/10) trail) r) :
    decideMove (v x) (LifecycleClick.state x (.typed q) (1/10) trail) ps ht =
      .returned [("initial",[.notBetter])] := by
  exact lowPlanAt x q ht none rfl (LifecycleCostLearning.Example.retryBelow LifecycleCostLearning.initial rfl) trail ps clear quiet

theorem failed : decideMove (v x) (bad x q) (supplied x) ht =
    .returned [("initial",[.notBetter])] := by
  rw [bad,v,(LifecycleClick.run_failed_fill x q).1]
  exact lowPlan x q ht _ _ rfl (by simp [LifecycleClick.state,LifecycleClick.workerHistory,LifecycleClick.reported,row,start,LifecycleClick.judge,LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal])

theorem noPattern : decideMove (v x) (fitted x q) [] ht =
    .missingPattern "initial" (key (pattern x)) := by
  have openRow : delivered (fitted x q) = false := by rw [LifecycleClick.fittedOne]; exact LifecycleClick.freshOpen x ()
  have offer := SituatedNextMove.named _ _ _ (SituatedNextMove.Example.oneInHand x q)
    ⟨0,by simp [LifecycleClick.catalogue,LifecycleClick.single]⟩
  have one : names (v x) (fitted x q) = [("initial",key (pattern x))] := by
    have mem : ("initial",key (pattern x)) ∈ names (v x) (fitted x q) :=
      (needed _ _ _).mpr offer
    have eq (k : Name) (h : k ∈ names (v x) (fitted x q)) : k = ("initial",key (pattern x)) := by
      have m := (needed _ _ _).mp h
      obtain ⟨i,id,ky⟩ := (SituatedNextMove.Example.oneInHand x q).2.1 _ _ m
      fin_cases i
      exact Prod.ext id.symm ky.symm
    cases e : names (v x) (fitted x q) with
    | nil => simp [e] at mem
    | cons k ks =>
      have same := eq k (by simp [e])
      have nd : (k::ks).Nodup := by
        rw [← e,names,List.nodup_reverse]
        exact List.nodup_dedup _
      cases ks with
      | nil => exact congrArg (· :: []) same
      | cons j js =>
        have jEq := eq j (by simp [e])
        exact ((List.nodup_cons.mp nd).1 (by simp [same,jEq])).elim
  rw [decideMove,if_neg (by simp [openRow])]
  have miss : catalogue (v x) (fitted x q) [] = .inl ("initial",key (pattern x)) := by
    rw [catalogue,one]; rfl
  exact finishEq _ _ _ miss _ (fun _ e => by cases e)

def operator : SavedOn Unit :=
  let r := row x
  let s := initial x
  {s with mission := {s.mission with rows := [{r with hole := {r.hole with resolver := .operator}}]}}

theorem onlyOperator : decideMove (v x) (operator x) [] ht =
    .returned [("initial",[.operator])] := by
  have menu : actions (v x) (operator x) = {.stop} := by
    simp [actions,LifecycleClick.menu,operator,initial,resume,LifecycleClick.resumeOn,
      LifecycleClick.fresh,LifecycleClick.freshFor,start,row,CanWork,canFill]
  have no : names (v x) (operator x) = [] :=
    by cases e : names (v x) (operator x) with
       | nil => rfl
       | cons k ks => have m := (needed _ _ k).mp (by rw [e]; simp); rcases k with ⟨id,k⟩; simp [menu] at m
  have table : catalogue (v x) (operator x) [] = .inr [] := by rw [catalogue,no]; rfl
  have out : delivered (operator x) = false := by
    simp [delivered,settled,operator,initial,resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,
      start,row,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,Finset.subset_iff]
  rw [resolved _ _ _ _ out table,returning _ _ _ _ out (.inl menu) (by simp [menu]) (by
    apply SituatedNextMove.noExtra
    intro r hr
    refine fun k => k.elim ?_ (fun h => h.1.2.1 (by simp [operator,initial,resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,start,row] at hr; subst r; rfl))
    simp [operator,initial,resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,start,row] at hr
    subst r
    simp [LifecycleSplit.listedAsk,LifecycleSplit.singleMiss,LifecycleClick.narrow,LifecycleClick.inHandParts,operator,initial,resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor])]
  simp [reasons,why,given,lackingList,LifecycleClick.maySplit,LifecycleClick.narrow,LifecycleClick.inHandParts,operator,initial,resume,LifecycleClick.resumeOn,LifecycleClick.fresh,LifecycleClick.freshFor,
    start,row,settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
    LifecycleHoleContext.Filled,Finset.subset_iff,waitingNeed,canFill]

open SituatedFitRow.Example (mixed view mixedMenu twoEntries)
open LifecycleFirstFit.Example (alt two other input)
open LifecycleStart (row)

theorem missingWithWork (ht : 2 ≤ T) :
    let s := SituatedFitRow.Example.mixed
    let c := SituatedFitRow.Example.view
    Action.fitRow "other" ∈ actions c s ∧
    decideMove c s [] ht = .missingPattern "initial" (key alt) := by
    dsimp only
    have d : delivered mixed = false := by
      simp [delivered,settled,mixed,two,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
        LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleFirstFit.Example.mission,
        LifecycleFirstFit.Example.ctx0,other,row,Finset.subset_iff]
    refine ⟨by simp [mixedMenu],?_⟩
    have m : ("initial", key alt) ∈ names view mixed := (needed _ _ _).mpr twoEntries.2
    have first : ∀ k ∈ names view mixed, k = ("initial",key alt) := by
      rintro ⟨id,k⟩ h
      have offered := (needed _ _ _).mp h
      simp [mixedMenu] at offered
      exact Prod.ext offered.1 offered.2
    have miss : catalogue view mixed [] = .inl ("initial",key alt) := by
      unfold catalogue
      cases h : names view mixed with
      | nil => simp [h] at m
      | cons k ks =>
        rw [first k (by simp [h])]
        rfl
    rw [decideMove,if_neg (by simp [d])]
    exact finishEq _ _ _ miss _ (fun _ e => by cases e)

namespace Chain
open LifecycleHoleRows.Apparatus (a1 a9)
open LifecyclePlanBoundary (credited supports)
open LifecycleHoleContext (Filled)
def root := {a1 "r" with belief := some (1/10)}
def mid := {a9 "r" with hole := {(a9 "r").hole with typing := .filled "middle"}}
def last := {mid with hole := {mid.hole with id := "C", typing := .filled "last"}, needs := some ["A9"]}
def chain : SavedOn (Fin 3) :=
  ⟨{(LifecycleClick.NeedsExample.startState "r").mission with rows := [root,mid,last]},[],[],none⟩

theorem noneCredited (r : Row) (hr : r ∈ chain.mission.rows) : ¬ credited chain.mission r := by
  intro h
  refine h (fun t => t ∉ chain.mission.rows) ?_ hr
  intro t filled support listed
  have blocked (i : String) (hi : i ∈ t.needs.getD []) : False := by
    obtain ⟨u,hu,_,bad|⟨ne,all⟩⟩ := support i hi
    · exact bad hu
    obtain ⟨v,hv⟩ := ne
    rcases all v hv with old|⟨w,hw,no,_⟩
    · exact Finset.notMem_empty _ old
    · exact no hw
  rcases List.mem_cons.mp listed with rfl|h
  · simp [root,a1,Filled] at filled
  rcases List.mem_cons.mp h with rfl|h
  · exact blocked "A1" (by simp [mid,a9])
  · rw [List.mem_singleton.mp h] at blocked
    exact blocked "A9" (by simp [last])

theorem notSettled (r : Row) (hr : r ∈ chain.mission.rows) : ¬ settled chain r := by
  rintro (done|⟨ne,all⟩)
  · exact noneCredited _ hr done
  obtain ⟨v,hv⟩ := ne
  rcases LifecycleFirstFit.factsHeld.mp (all hv) with old|⟨u,hu,done,_⟩
  · exact Finset.notMem_empty _ old
  · exact noneCredited u hu done

theorem chainReturn (ht : 2 ≤ T) :
    decideMove view chain [] ht =
      .returned [("A1",[.notBetter]),("A9",[.waiting "A1"]),("C",[.waiting "A9"])] := by
  have openRow : delivered chain = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    exact notSettled root (by simp [chain]) (of_decide_eq_true (List.all_eq_true.mp h root (by simp [chain])) rfl)
  have menu : actions view chain = {.attemptFill "A1",.stop} := by
    have rootOpen := notSettled root (by simp [chain])
    have midOpen := notSettled mid (by simp [chain])
    have lastOpen := notSettled last (by simp [chain])
    simp only [actions,LifecycleClick.menu,show chain.mission.rows = [root,mid,last] from rfl,
      List.flatMap_cons,List.flatMap_nil,if_neg rootOpen,if_neg midOpen,if_neg lastOpen]
    simp [CanWork,canFill,LifecycleHoleRows.Available,root,mid,last,a1,a9,waitingNeed]
    ext a
    simp [show chain.mission.rows = [root,mid,last] from rfl,root,a1]
    tauto
  have table : catalogue view chain [] = .inr [] := by
    have no : names view chain = [] := by
      cases h : names view chain with
      | nil => rfl
      | cons k ks =>
        have m := (needed _ _ k).mp (by rw [h]; simp)
        rcases k with ⟨id,k⟩
        simp [menu] at m
    rw [catalogue,no]; rfl
  have stop : ¬ beats chain "A1" := LifecycleClick.losesRetry
  rw [resolved _ _ _ _ openRow table,returning _ _ _ _ openRow (.inr ⟨_,menu⟩) _ (by apply SituatedNextMove.noExtra; simp [LifecycleSplit.canAsk,LifecycleSplit.listedAsk,LifecycleClick.workerReady,LifecycleClick.reported,LifecycleClick.workerHistory,chain,root,mid,last,a1,a9])]
  · have no : ∀ i, ¬ met chain i := fun i ⟨r,hr,_,h⟩ => notSettled _ hr h
    have a := notSettled root (by simp [chain])
    have b := notSettled mid (by simp [chain])
    have c := notSettled last (by simp [chain])
    simp only [reasons,show chain.mission.rows = [root,mid,last] from rfl,List.filter_cons,
      List.filter_nil,a,b,c,not_false_eq_true]
    simp [why,show chain.trail = [] from rfl,given,lackingList,LifecycleClick.maySplit,root,mid,last,a1,a9,Filled,canFill,LifecycleHoleRows.Available,waitingNeed,no,stop,
      show chain.mission.rows = [root,mid,last] from rfl,CanWork]
  · intro a ha ne
    have eq : a = .attemptFill "A1" := by simpa [menu,ne] using ha
    subst a
    refine ⟨?_,by unfold writes; split <;> simp⟩
    unfold holeTies
    intro mem
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp mem
    let idle := (⟨Action.stop,SituatedNextMove.idle view chain⟩ : ↥(SituatedNextMove.holeMenu view chain))
    have least := (Finset.mem_filter.mp hu).2 idle
    rw [SituatedNextMove.sameScore,SituatedNextMove.sameScore] at least
    rw [show (⟨idle.val,(Finset.mem_filter.mp idle.property).1⟩ : LifecycleClick.Work view chain) =
      LifecycleClick.idle _ _ from Subtype.ext rfl] at least
    simp only [LifecycleClick.holeScore,eq,show LifecycleClick.prior chain (.attemptFill "A1") = 1/10 from rfl] at least
    have worse := LifecycleCostLearning.Example.retryBelow LifecycleCostLearning.initial rfl
    exact (not_le_of_gt worse) least
end Chain
end Example
end
end DarkTower.WarMachine.SituatedMove
