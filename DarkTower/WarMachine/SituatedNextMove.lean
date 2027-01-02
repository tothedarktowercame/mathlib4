import DarkTower.WarMachine.SituatedSplitRow
import DarkTower.WarMachine.SituatedFitRow

/-! # The next move of a situated mission

Read the first move of SituatedFitRow.trial. Provisionally each choice plans
afresh at the full supplied length, rather than the remaining run length.
Hand-over uses LifecycleClick.holeScore with only attempts and stop.
Each action has its own cost likelihood in LifecycleCostLearning.score.
The shared trialOn is the fixed-cost comparison only. A pattern write waits outside both trials: a row without
a pattern waits while other work goes on. The first row, then the first
fit in its trail order, wins a tie, with hand-over last. This order is
provisional pending entry 7. The hand-over forecast is provisional on 16f.
-/

namespace DarkTower.WarMachine.SituatedNextMove
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyHorizon PolicyRollout
open LifecycleClick (Action ViewOn SavedOn actions delivered finish)
open LifecycleFirstFit (Catalogue)
open SituatedFitRow (Entry InHand requests)
open scoped Classical
noncomputable section

local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V]
  (c : ViewOn V) (fits : Catalogue V) (s : SavedOn V)

variable {T : ℕ} (ht : 2 ≤ T)

def tied {A : Type} [Fintype A] [DecidableEq A]
    (t : SituatedFitRow.ModelTrial V A T) : Finset (Move A Empty) :=
  Finset.univ.filter (t.Selects (fun _ => (((finish s,start),none,none),none))
    t.betaPrior 0 (by omega))

theorem greatest {A : Type} [Fintype A] [DecidableEq A]
    (t : SituatedFitRow.ModelTrial V A T) (u : Move A Empty) :
    u ∈ tied s ht t ↔ t.Selects (fun _ => (((finish s,start),none,none),none))
      t.betaPrior 0 (by omega) u := by simp [tied]

theorem someMove {A : Type} [Fintype A] [DecidableEq A]
    (t : SituatedFitRow.ModelTrial V A T) : (tied s ht t).Nonempty := by
  letI : Nonempty (Move A Empty) := ⟨.handOver⟩
  obtain ⟨u,h⟩ := t.exists_selects (fun _ => (((finish s,start),none,none),none))
    t.betaPrior 0 (by omega)
  exact ⟨u,(greatest s ht t u).mpr h⟩

def typing (i : SituatedMissionTrial.I fits) : Action :=
  .typeHole (fits.get i).1.rowId (LifecycleClick.key (fits.get i).1)

def translate {A : Type} (f : A → Action) : Move A Empty → Option Action
  | .addSquare i => some (f i)
  | .addJoining j => j.elim
  | .handOver => none

/-- None in this set is hand-over, before the hole trial has been run. -/
def winnersFor (rs : Finset String) :
    (SituatedFitRow.ModelTrial V (SituatedMissionTrial.I fits) T ⊕
      SituatedFitRow.ModelTrial V (Entry fits rs) T) → Finset (Option Action)
  | .inl t => (tied s ht t).image (translate (typing fits))
  | .inr t => (tied s ht t).image (translate (Sum.elim (typing fits) (fun i => .fitRow i.val)))

/-- The extra entries follow ordinary moves, in row order and then saved
draft order. The order used to break a tie is given by ordered. -/
def extra := s.mission.rows.flatMap fun r =>
  if LifecycleSplit.askNow c s r then [Sum.inl r.hole.id]
  else if LifecycleSplit.canAsk c s r ∧ LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse = false then
    (LifecycleSplit.pending c s r.hole.id).map Sum.inr
  else ([] : List (SituatedSplitRow.Candidate V))

def splitAction : SituatedSplitRow.Candidate V → Action
  | .inl id => .askSplit id
  | .inr p => .splitBy p.parent.hole.id p.name

def planMenu := actions c s ∪ ((extra c s).map splitAction).toFinset

theorem noExtra (h : ∀ r ∈ s.mission.rows, ¬ LifecycleSplit.canAsk c s r) :
    extra c s = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro r hr
  simp [LifecycleSplit.askNow,h r hr]

theorem noTextList (h : ∀ r ∈ s.mission.rows,
    LifecycleSplit.parentStatement s r = none ∧ ¬ LifecycleClick.workerReady c s r) :
    extra c s = [] :=
  noExtra _ _ fun r hr => LifecycleSplit.noList c s r (h r hr).1 (h r hr).2

theorem noWorkEntries (h : ∀ a ∈ actions c s, (∀ i, a ≠ .fitRow i) ∧ (∀ i k, a ≠ .typeHole i k))
    (noWorker : ∀ r ∈ s.mission.rows, ¬ LifecycleClick.workerReady c s r)
    (openWrite : ∀ r ∈ s.mission.rows, ¬ LifecycleClick.closed s r.hole.id c.textHash .write) :
    extra c s = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro r hr
  have no : ¬ (LifecycleSplit.canAsk c s r ∧ LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse = false) := by
    rintro ⟨ok,write⟩
    have ok := ok.resolve_right (noWorker r hr)
    have each (a : Action) (mem : a ∈ LifecycleClick.offer c s r) : a ∈ actions c s := by
      simp only [actions,LifecycleClick.menu,Finset.mem_insert,List.mem_toFinset,List.mem_flatMap]
      exact .inr ⟨r,hr,by simp [ok.1.2.2.2.1,ok.2.1,mem]⟩
    cases e : LifecycleClick.typingKeys c s r with
    | nil =>
      exact (h _ (each (.fitRow r.hole.id) (by exact (LifecycleClick.offersFitting c s r _).mpr ⟨rfl,(LifecycleClick.typingKeysEmpty c s r).mp e,write,openWrite r hr⟩))).1 _ rfl
    | cons k ks =>
      exact (h _ (each (.typeHole r.hole.id k) (by simp [e]))).2 _ _ rfl
  have ask : ¬ LifecycleSplit.askNow c s r := fun t => no ⟨t.1,t.2.2.1⟩
  simp [ask,no]

theorem oneFactNoSplit (r : LifecycleHoleRows.Row) (_h : (s.mission.wantOf r.hole.id).card ≤ 1)
    (no : ¬ LifecycleClick.reported c s r)
    (missing : r.hole.typing ≠ .untyped ∨ LifecycleSplit.parentStatement s r = none) :
    ¬ LifecycleSplit.canAsk c s r := by
  rintro (listed|worker)
  · obtain ⟨⟨_,_,untyped,_⟩,_,l,read,_⟩ := listed
    rcases missing with typed|noList
    · exact typed untyped
    · simp [noList] at read
  · exact no worker.2.2.2.2

theorem singleFact [Subsingleton V] (r : LifecycleHoleRows.Row)
    (no : ¬ LifecycleClick.reported c s r)
    (missing : r.hole.typing ≠ .untyped ∨ LifecycleSplit.parentStatement s r = none) :
    ¬ LifecycleSplit.canAsk c s r :=
  oneFactNoSplit c s r (Finset.card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _) no missing

theorem noAttemptEntries (h : ∀ a ∈ actions c s, (∀ i, a ≠ .fitRow i) ∧ (∀ i k, a ≠ .typeHole i k))
    (off : ∀ i, Action.attemptFill i ∉ actions c s)
    (openWrite : ∀ r ∈ s.mission.rows, ¬ LifecycleClick.closed s r.hole.id c.textHash .write) :
    extra c s = [] :=
  noWorkEntries _ _ h (fun r _ ok => off _ (LifecycleClick.workerOffer c s r ok)) openWrite

theorem splitClosed (r : LifecycleHoleRows.Row) (h : LifecycleClick.closed s r.hole.id c.textHash .split) :
    ¬ LifecycleSplit.askNow c s r := fun t => t.2.2.2 h

theorem closedWrite (id : String) (h : LifecycleClick.closed s id c.textHash .write) :
    Action.writePattern id ∉ planMenu c s := by
  intro mem
  rcases Finset.mem_union.mp mem with old|new
  · simp only [actions,LifecycleClick.menu,Finset.mem_insert,reduceCtorEq,false_or,
      List.mem_toFinset,List.mem_flatMap] at old
    obtain ⟨r,_,m⟩ := old
    split at m
    · contradiction
    simp only [List.mem_append] at m
    rcases m with left|right
    · split at left
      · obtain ⟨eq,_,_,fresh⟩ := (LifecycleClick.offersWriting _ _ _ _).mp left
        exact fresh (by rw [← eq]; exact h)
      · contradiction
    · split at right <;> simp at right
  · obtain ⟨k,_,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp new)
    cases k <;> contradiction

theorem closedSplit (id : String) (h : LifecycleClick.closed s id c.textHash .split) :
    Action.askSplit id ∉ planMenu c s := by
  intro mem
  rcases Finset.mem_union.mp mem with old|new
  · simp only [actions,LifecycleClick.menu,Finset.mem_insert,reduceCtorEq,false_or,
      List.mem_toFinset,List.mem_flatMap] at old
    obtain ⟨r,_,m⟩ := old
    unfold LifecycleClick.offer at m
    split_ifs at m <;> simp at m
  · obtain ⟨k,there,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp new)
    cases k with
    | inr _ => contradiction
    | inl i =>
      cases eq
      obtain ⟨r,_,m⟩ := List.mem_flatMap.mp there
      split at m
      · rename_i good
        have eq := List.mem_singleton.mp m
        cases eq
        exact good.2.2.2 h
      · split at m
        · obtain ⟨_,_,eq⟩ := List.mem_map.mp m
          contradiction
        · contradiction

/-- On rows without a negative answer the old ordering and menus
are recovered with precisely the same entries. The trial reads only
these entries and the unchanged forecasts. -/
theorem oldEntries (h : ∀ r ∈ s.mission.rows, ¬ LifecycleClick.closed s r.hole.id c.textHash .write ∧
                         ¬ LifecycleClick.closed s r.hole.id c.textHash .split)
    (full : ∀ r ∈ s.mission.rows, ∀ k ∈ LifecycleClick.fitsInHand c s r, LifecycleClick.coversKey c s r k) :
    let ordinary := fun r : LifecycleHoleRows.Row =>
      if (LifecycleClick.fitsInHand c s r).isEmpty then
        [if LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse then
           Action.writePattern r.hole.id else .fitRow r.hole.id]
      else (LifecycleClick.fitsInHand c s r).map (Action.typeHole r.hole.id)
    let more := s.mission.rows.flatMap fun r =>
      if LifecycleSplit.canAsk c s r ∧ LifecycleSplit.pending c s r.hole.id = [] ∧
         LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse = false then [Sum.inl r.hole.id]
      else if LifecycleSplit.canAsk c s r ∧ LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse = false then
        (LifecycleSplit.pending c s r.hole.id).map Sum.inr
      else ([] : List (SituatedSplitRow.Candidate V))
    actions c s = LifecycleClick.menu s (LifecycleClick.settled s) ordinary ∧ extra c s = more := by
  dsimp only
  constructor
  · unfold actions LifecycleClick.menu
    congr 2
    apply List.flatMap_congr
    intro r hr
    rw [LifecycleClick.oldOffer c s r (h r hr).1 (full r hr)]
  · unfold extra
    apply List.flatMap_congr
    intro r hr
    simp only [LifecycleSplit.askNow,(h r hr).2,not_false_eq_true,and_true]

theorem ordinaryMenu (h : extra c s = []) : planMenu c s = actions c s := by
  simp [planMenu,h]

def ordinaryWinners (hand : InHand c fits s) :=
  winnersFor fits s ht (requests c s) (SituatedFitRow.trial c fits s ht hand)

def extendedAction (rs : Finset String) (ps : Finset (SituatedSplitRow.Candidate V)) :
    SituatedSplitRow.Entry fits rs ps → Action :=
  Sum.elim (Sum.elim (typing fits) (fun i => .fitRow i.val)) (fun i => splitAction i.val)

def winners (hand : InHand c fits s) :=
  if extra c s = [] then ordinaryWinners c fits s ht hand
  else (tied s ht (SituatedSplitRow.trial c s fits ht hand (extra c s))).image
    (translate (extendedAction fits (requests c s) (extra c s).toFinset))

theorem ordinaryTrial (hand : InHand c fits s) (h : extra c s = []) :
    winners c fits s ht hand = winnersFor fits s ht (requests c s) (SituatedFitRow.trial c fits s ht hand) :=
  if_pos h

theorem named (hand : InHand c fits s) (i : SituatedMissionTrial.I fits) :
    typing fits i ∈ actions c s := by
  obtain ⟨r,e,h⟩ := hand.1 i
  simpa [typing, e.fit.2.2.1.2.1] using h

theorem ordinaryOffered (hand : InHand c fits s) {a : Action}
    (h : some a ∈ ordinaryWinners c fits s ht hand) : a ∈ actions c s := by
  unfold ordinaryWinners at h
  cases e : SituatedFitRow.trial c fits s ht hand with
  | inl t =>
    rw [e,winnersFor] at h
    obtain ⟨u,_,eq⟩ := Finset.mem_image.mp h
    cases u with
    | addSquare i => cases eq; exact named c fits s hand i
    | addJoining j => exact j.elim
    | handOver => contradiction
  | inr t =>
    rw [e,winnersFor] at h
    obtain ⟨u,_,eq⟩ := Finset.mem_image.mp h
    cases u with
    | addSquare i =>
      cases i with
      | inl j => cases eq; exact named c fits s hand j
      | inr j => cases eq; exact (SituatedFitRow.offered c s _).mp j.property
    | addJoining j => exact j.elim
    | handOver => contradiction

theorem planOffered (hand : InHand c fits s) {a : Action}
    (h : some a ∈ winners c fits s ht hand) : a ∈ planMenu c s := by
  unfold winners at h
  split at h
  · exact Finset.mem_union_left _ (ordinaryOffered c fits s ht hand h)
  obtain ⟨u,_,eq⟩ := Finset.mem_image.mp h
  cases u with
  | addJoining j => exact j.elim
  | handOver => contradiction
  | addSquare i =>
    cases i with
    | inl i =>
      cases i with
      | inl j => cases eq; exact Finset.mem_union_left _ (named c fits s hand j)
      | inr j => cases eq; exact Finset.mem_union_left _ ((SituatedFitRow.offered c s _).mp j.property)
    | inr i =>
      cases eq
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_toFinset.mp i.property)))

theorem order (t : SavedOn V) (cost : s.current = t.current) (perm : s.mission.rows.Perm t.mission.rows)
    (same : s.mission.wantOf = t.mission.wantOf) (held : finish s = finish t)
    (given : s.mission.stated.holds = t.mission.stated.holds)
    (trail : s.trail = t.trail)
    (waiting : ∀ r ∈ s.mission.rows, LifecycleClick.waits s r ↔ LifecycleClick.waits t r)
    (credit : ∀ r ∈ s.mission.rows, LifecyclePlanBoundary.credited s.mission r ↔ LifecyclePlanBoundary.credited t.mission r) (first : InHand c fits s) (second : InHand c fits t)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup) (extraEq : extra c s = extra c t) :
    winners c fits s ht first = winners c fits t ht second := by
  have ids : requests c s = requests c t := by
    simp [requests,SituatedFitRow.sameMenu c s t perm same held trail waiting credit]
  have eq := SituatedFitRow.order c fits s ht t perm same held trail cost given waiting credit first second unique
  unfold winners
  rw [extraEq]
  by_cases empty : extra c t = []
  case neg =>
    rw [if_neg empty,if_neg empty]
    have ext := SituatedSplitRow.order c s fits ht t cost perm same held given trail waiting credit unique first second (extra c t)
    unfold SituatedSplitRow.trial at ext ⊢
    rw [ids] at ext ⊢
    rw [eq_of_heq ext]
    simp only [tied,held]
  rw [if_pos empty,if_pos empty]
  unfold ordinaryWinners SituatedFitRow.trial
  generalize hs : requests c s = rs
  generalize hrt : requests c t = rt
  rw [hs,hrt] at ids
  subst rt
  have trials : SituatedFitRow.trialFor c fits s rs ht =
      SituatedFitRow.trialFor c fits t rs ht := by
    unfold SituatedFitRow.trial at eq
    rw [hs,hrt] at eq
    exact eq_of_heq eq
  rw [trials]
  cases SituatedFitRow.trialFor c fits t rs ht <;>
    simp [winnersFor,tied,held]

def holeMenu := (actions c s).filter fun a => a = .stop ∨ ∃ i, a = .attemptFill i

theorem idle : Action.stop ∈ holeMenu c s := by simp [holeMenu,actions,LifecycleClick.menu]

def holeTies :=
  (Finset.univ.filter fun a : ↥(holeMenu c s) =>
    ∀ b : ↥(holeMenu c s), LifecycleClick.holeScore s (holeMenu c s) a ≤
      LifecycleClick.holeScore s (holeMenu c s) b).image Subtype.val

theorem holeNonempty : (holeTies c s).Nonempty := by
  letI : Nonempty ↥(holeMenu c s) := ⟨⟨_,idle c s⟩⟩
  obtain ⟨a,_,h⟩ := Finset.exists_min_image Finset.univ
    (LifecycleClick.holeScore s (holeMenu c s)) Finset.univ_nonempty
  exact ⟨a.val,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun b => h b (Finset.mem_univ _)⟩,rfl⟩⟩

theorem sameScore (a : ↥(holeMenu c s)) :
    LifecycleClick.holeScore s (holeMenu c s) a =
      LifecycleClick.holeScore s (actions c s) ⟨a.val,(Finset.mem_filter.mp a.property).1⟩ := rfl

theorem startingScore (a : ↥(holeMenu c s)) (base : s.current = none) :
    LifecycleClick.holeScore s (holeMenu c s) a =
      LifecycleClick.G c s ⟨a.val,(Finset.mem_filter.mp a.property).1⟩ +
      (Real.log 2 / 42 : ℝ) := by
  rw [LifecycleClick.directG]
  rcases (Finset.mem_filter.mp a.property).2 with stop|⟨i,fill⟩
  · rw [LifecycleClick.holeScore,stop,base]
    exact (LifecycleCostLearning.stopCost _).trans (by dsimp only [Option.getD,LifecyclePreferenceTable.startReadout]; rw [LifecycleCostLearning.Example.startExtra]; rfl)
  · rw [LifecycleClick.holeScore,fill,base]
    exact (LifecycleCostLearning.attemptCost _ _).trans (by dsimp only [Option.getD,LifecyclePreferenceTable.startReadout]; rw [LifecycleCostLearning.Example.startExtra]; rfl)

theorem startingOrder (a b : ↥(holeMenu c s)) (base : s.current = none) :
    LifecycleClick.holeScore s _ a ≤ LifecycleClick.holeScore s _ b ↔
      LifecycleClick.G c s ⟨a.val,(Finset.mem_filter.mp a.property).1⟩ ≤
      LifecycleClick.G c s ⟨b.val,(Finset.mem_filter.mp b.property).1⟩ := by
  rw [startingScore c s a base,startingScore c s b base,LifecycleCostLearning.shiftOrder]

theorem fixedScore (a : ↥(holeMenu c s)) :
    LifecycleClick.scoreOn s (holeMenu c s) a =
      LifecycleClick.G c s ⟨a.val,(Finset.mem_filter.mp a.property).1⟩ := by
  simp [LifecycleClick.G,LifecycleClick.scoreOn,Trial.expectedFreeEnergy,
    DarkTower.AIF.expectedFreeEnergy,horizonEFE_one,stepTerm,
    Trial.noveltyFrom,Trial.noveltyStep,LifecycleClick.trialOn,stepRisk,
    stepAmbiguity,predictedOutcome,rolloutState,
    policySeq,restOfPolicy,planningModel,rowEntropy,
    LifecycleClick.forecast,initialBeliefAsBelief,Trial.beliefUnder]
  rfl

theorem holeSelected (a : ↥(holeMenu c s)) (base : s.current = none)
    (h : ∀ b, LifecycleClick.holeScore s (holeMenu c s) a ≤ LifecycleClick.holeScore s (holeMenu c s) b) :
    let t := LifecycleClick.trialOn s (holeMenu c s)
    t.Selects LifecycleFirstStep.obs t.betaPrior 0 Nat.one_pos a := by
  let t := LifecycleClick.trialOn s (holeMenu c s)
  change t.Selects LifecycleFirstStep.obs t.betaPrior 0 Nat.one_pos a
  intro b
  have mass (v : ↥(holeMenu c s)) :
      t.actionMass LifecycleFirstStep.obs t.betaPrior 0 Nat.one_pos v =
        t.policyPosterior LifecycleFirstStep.obs t.betaPrior 0 (fun _ => v) := by
    rw [Trial.actionMass, Finset.sum_eq_single (fun _ => v)]
    · simp
    · intro p _ ne
      exact if_neg fun e => ne (by funext i; fin_cases i; exact e)
    · simp
  rw [mass, mass]
  unfold Trial.policyPosterior extendedPolicyPosterior
  apply ENNReal.div_le_div_right
  unfold extendedPolicyWeight
  apply mul_le_mul_right
  apply EReal.exp_monotone
  dsimp only
  rw [Trial.freeEnergy_zero _ _ _ (fun _ => a)]
  rw [sub_eq_add_neg, sub_eq_add_neg]
  apply add_le_add_left
  apply EReal.neg_le_neg_iff.mpr
  have h₀ := (startingOrder c s a b base).mp (h b)
  rw [← fixedScore c s a,← fixedScore c s b] at h₀
  exact mul_le_mul_of_nonneg_left h₀
    (EReal.coe_nonneg.mpr (PolicyPrecision.policyPrecision_pos _).le)

theorem noAttempt (h : Action.stop ∈ holeTies c s) : SituatedHandOver.attempts c s = ∅ := by
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp h
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨mem,win⟩ := (SituatedHandOver.offered c s i).mp hi
  let b : ↥(holeMenu c s) := ⟨_,Finset.mem_filter.mpr ⟨mem,Or.inr ⟨i,rfl⟩⟩⟩
  have least := (Finset.mem_filter.mp ha).2 b
  rw [sameScore c s,sameScore c s] at least
  have idleEq : (⟨a.val,(Finset.mem_filter.mp a.property).1⟩ : LifecycleClick.Work c s) =
      LifecycleClick.idle c s := Subtype.ext eq
  rw [idleEq] at least
  exact (not_lt_of_ge least) ((SituatedHandOver.comparison c s i mem).mp win)

/-- A candidate part is already in hand. Provisionally put a split
question immediately before its own fit request. This is only the order
of tied actions. The paired question also moves ahead of ordinary
actions on later rows. The ordinary actions retain their relative order.
A negative division answer still leaves the ordinary fit available. -/
def beforeFit (xs ys : List Action) :=
  (xs.flatMap fun a => match a with
    | .fitRow i => if Action.askSplit i ∈ ys then [.askSplit i,a] else [a]
    | _ => [a]) ++
  ys.filter fun a => match a with
    | .askSplit i => decide (Action.fitRow i ∉ xs)
    | _ => true

theorem beforeFit_mem (xs ys : List Action) (a : Action) :
    a ∈ beforeFit xs ys ↔ a ∈ xs ++ ys := by
  simp only [beforeFit,List.mem_append,List.mem_flatMap,List.mem_filter]
  constructor
  · rintro (⟨b,h,e⟩|⟨h,_⟩)
    · cases b <;> try {simp only [List.mem_singleton] at e; cases e; exact .inl h}
      rename_i i
      change a ∈ (if Action.askSplit i ∈ ys then [.askSplit i,.fitRow i] else [.fitRow i]) at e
      by_cases ok : Action.askSplit i ∈ ys
      · rw [if_pos ok] at e
        simp at e
        rcases e with rfl|rfl
        · exact .inr ok
        · exact .inl h
      · rw [if_neg ok] at e
        exact .inl ((List.mem_singleton.mp e) ▸ h)
    · exact .inr h
  · rintro (h|h)
    · left
      refine ⟨a,h,?_⟩
      cases a <;> simp
      split <;> simp
    · cases a <;> try exact .inr ⟨h,rfl⟩
      rename_i i
      by_cases here : Action.fitRow i ∈ xs
      · exact .inl ⟨_,here,by simp [h]⟩
      · exact .inr ⟨h,by simp [here]⟩

theorem beforeFit_old (xs ys : List Action)
    (none : ∀ i, Action.fitRow i ∈ xs → Action.askSplit i ∉ ys) :
    beforeFit xs ys = xs ++ ys := by
  unfold beforeFit
  have left : (xs.flatMap fun a => match a with
    | .fitRow i => if Action.askSplit i ∈ ys then [.askSplit i,a] else [a]
    | _ => [a]) = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.flatMap_cons,ih (fun i h => none i (List.mem_cons_of_mem _ h))]
      cases a <;> try rfl
      rename_i i
      simp [none i List.mem_cons_self]
  rw [left,List.filter_eq_self.mpr]
  intro a ha
  cases a <;> try rfl
  rename_i i
  exact decide_eq_true fun h => none i h ha

@[simp] theorem beforeFit_nil (xs : List Action) : beforeFit xs [] = xs := by
  rw [beforeFit_old _ _ (by simp),List.append_nil]

def ordered := beforeFit (s.mission.rows.flatMap fun r =>
  if LifecycleClick.settled s r then [] else
    (if LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id "") then
      LifecycleClick.offer c s r else []) ++
    (if LifecycleClick.canFill s r r.hole.id then [.attemptFill r.hole.id] else [])) ((extra c s).map splitAction)

/-- Without candidate parts or a single missed quotation, a split question can only concern a
typed worker's row. That row cannot also ask for a fit. -/
theorem noPairedQuestions (unique : (s.mission.rows.map (·.hole.id)).Nodup)
    (none : ∀ r ∈ s.mission.rows, LifecycleClick.narrow c s r = [] ∧ LifecycleClick.inHandParts c s r = [] ∧ ¬ LifecycleSplit.singleMiss c s r) :
    ∀ i, Action.fitRow i ∈ actions c s → Action.askSplit i ∉ (extra c s).map splitAction := by
  intro i fit splitQuestion
  obtain ⟨entry,mem,eq⟩ := List.mem_map.mp splitQuestion
  cases entry with
  | inr p => contradiction
  | inl id =>
    cases eq
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp mem
    split at h
    · rename_i ask
      have key := (List.mem_singleton.mp h)
      cases key
      rcases ask.1 with listed|worker
      · rcases listed.1.2.2.2.2 with h|h|h
        · exact h (none r hr).1
        · exact h (none r hr).2.1
        · exact (none r hr).2.2 h
      · simp only [actions,LifecycleClick.menu,Finset.mem_insert,reduceCtorEq,false_or,
          List.mem_toFinset,List.mem_flatMap] at fit
        obtain ⟨t,ht,offered⟩ := fit
        split at offered
        · contradiction
        rcases List.mem_append.mp offered with left|right
        · split at left
          · rename_i work
            have same := List.inj_on_of_nodup_map unique hr ht
              ((LifecycleClick.offersFitting c s t _).mp left).1
            subst t
            obtain ⟨q,typed⟩ := worker.1.2.2.2.1
            simp [LifecycleHoleWork.CanWork,typed] at work
          · simp at left
        · split at right <;> simp at right
    · split at h
      · obtain ⟨_,_,eq⟩ := List.mem_map.mp h
        contradiction
      · simp at h

/-- With no incomplete hand and no simultaneous split question, the
pre-filter offer and tie list are identical, including closed requests. -/
theorem unchangedOrder
    (full : ∀ r ∈ s.mission.rows, ∀ k ∈ LifecycleClick.fitsInHand c s r, LifecycleClick.coversKey c s r k)
    (plain : ∀ i, Action.fitRow i ∈ actions c s → Action.askSplit i ∉ (extra c s).map splitAction) :
    let priorOffer := fun r : LifecycleHoleRows.Row =>
      (LifecycleClick.fitsInHand c s r).map (Action.typeHole r.hole.id) ++
      if LifecycleClick.fullInHand c s r then [] else
      if LifecycleClick.closed s r.hole.id c.textHash .write then [] else
        [if LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse then
          Action.writePattern r.hole.id else .fitRow r.hole.id]
    let priorOrder := (s.mission.rows.flatMap fun r =>
      if LifecycleClick.settled s r then [] else
        (if LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id "") then priorOffer r else []) ++
        (if LifecycleClick.canFill s r r.hole.id then [.attemptFill r.hole.id] else [])) ++
      (extra c s).map splitAction
    actions c s = LifecycleClick.menu s (LifecycleClick.settled s) priorOffer ∧ ordered c s = priorOrder := by
  dsimp only
  constructor
  · unfold actions LifecycleClick.menu
    congr 2
    apply List.flatMap_congr
    intro r hr
    rw [LifecycleClick.offer,LifecycleClick.typedKeys _ _ _ (full r hr)]
  · unfold ordered
    rw [beforeFit_old _ _ (fun i fit => plain i (Finset.mem_insert_of_mem (List.mem_toFinset.mpr fit)))]
    congr 1
    apply List.flatMap_congr
    intro r hr
    rw [LifecycleClick.offer,LifecycleClick.typedKeys _ _ _ (full r hr)]

theorem mem_ordered (a : Action) :
    a ∈ ordered c s ↔ a ∈ (s.mission.rows.flatMap fun r =>
      if LifecycleClick.settled s r then [] else
        (if LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id "") then
          LifecycleClick.offer c s r else []) ++
        (if LifecycleClick.canFill s r r.hole.id then [.attemptFill r.hole.id] else [])) ++
        (extra c s).map splitAction :=
  beforeFit_mem _ _ _

theorem covers {a : Action} (h : a ∈ actions c s) (ne : a ≠ .stop) :
    a ∈ ordered c s := by
  exact (mem_ordered c s a).mpr (List.mem_append_left _ (by simpa [actions,LifecycleClick.menu,ne] using h))

theorem covered {a : Action} (h : a ∈ planMenu c s) (ne : a ≠ .stop) : a ∈ ordered c s := by
  rcases Finset.mem_union.mp h with old|new
  · exact covers c s old ne
  · exact (mem_ordered c s a).mpr (List.mem_append_right _ (List.mem_toFinset.mp new))

theorem ordinaryOnly (h : extra c s = []) {a : Action} (mem : a ∈ ordered c s) :
    a ∈ actions c s := by
  simp only [ordered,h,List.map_nil,beforeFit_nil] at mem
  exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr mem)

def first (xs : List Action) (set : Finset Action) :=
  xs.find? fun a => decide (a ∈ set)

/-- The order alone can change a cross-row tie, given these winners. -/
theorem crossRow :
    let xs := [Action.fitRow "a",Action.fitRow "b"]
    let ys := [Action.askSplit "a"]
    let tied := {Action.fitRow "b",Action.askSplit "a"}
    first (xs ++ ys) tied = some (.fitRow "b") ∧
    first (beforeFit xs ys) tied = some (.askSplit "a") := by
  simp [first,beforeFit]

theorem member {xs : List Action} {set : Finset Action} {a : Action}
    (h : first xs set = some a) : a ∈ set := by
  unfold first at h
  have hh := List.find?_some (p := fun b => decide (b ∈ set)) h
  exact of_decide_eq_true hh

def writes :=
  if ∃ a ∈ actions c s, (∃ i, a = .fitRow i) ∨ ∃ i k, a = .typeHole i k then ∅
  else (actions c s).filter fun a => ∃ i, a = .writePattern i

def handOver : Action :=
  let a := (first (ordered c s) (holeTies c s)).getD .stop
  if a = .stop then (first (ordered c s) (writes c s)).getD .stop else a

def additions (hand : InHand c fits s) :=
  (winners c fits s ht hand).biUnion fun u => match u with | none => ∅ | some a => {a}

theorem addition (hand : InHand c fits s) (a : Action) :
    a ∈ additions c fits s ht hand ↔ some a ∈ winners c fits s ht hand := by
  rw [additions,Finset.mem_biUnion]
  constructor
  · rintro ⟨u,hu,ha⟩
    cases u with
    | none => simp at ha
    | some b => simp at ha; subst a; exact hu
  · exact fun h => ⟨_,h,by simp⟩

def choose (hand : InHand c fits s) : Action :=
  if delivered s then .done else
    (first (ordered c s) (additions c fits s ht hand)).getD (handOver c s)

/-- Equality of the trial includes every policy's weight and score. The
same menu then gives the same tied moves and the same ordered choice. -/
theorem separateMenu (hand : InHand c fits s)
    (h : SituatedSplitRow.separate (extra c s).toFinset) :
    let rs := requests c s
    let ps := (extra c s).toFinset
    let prev := SituatedFitRow.buildTrial s (SituatedSplitRow.prediction c s fits rs ps)
      (SituatedSplitRow.oldAllowed c s fits rs ps) ht
    let ties := if extra c s = [] then ordinaryWinners c fits s ht hand
      else (tied s ht prev).image (translate (extendedAction fits rs ps))
    let work := ties.biUnion fun u => match u with | none => ∅ | some a => {a}
    SituatedSplitRow.allowed c s fits rs ps = SituatedSplitRow.oldAllowed c s fits rs ps ∧
    SituatedSplitRow.trial c s fits ht hand (extra c s) = prev ∧
    winners c fits s ht hand = ties ∧
    choose c fits s ht hand = (if delivered s then .done else (first (ordered c s) work).getD (handOver c s)) := by
  intro rs ps prev ties work
  have eq := SituatedSplitRow.sameAllowed c s fits rs ps h
  have trial : SituatedSplitRow.trial c s fits ht hand (extra c s) = prev := by
    unfold SituatedSplitRow.trial
    rw [eq]
  have same : winners c fits s ht hand = ties := by
    unfold winners
    rw [trial]
  exact ⟨eq,trial,same,by unfold choose additions; rw [same]⟩

/-- Reconstruct the unguarded menus, both trials and the first action
on a text for which neither request has been declined. -/
theorem oldChoice (hand : InHand c fits s) (h : ∀ r ∈ s.mission.rows, ¬ LifecycleClick.closed s r.hole.id c.textHash .write ∧
                         ¬ LifecycleClick.closed s r.hole.id c.textHash .split)
    (full : ∀ r ∈ s.mission.rows, ∀ k ∈ LifecycleClick.fitsInHand c s r, LifecycleClick.coversKey c s r k)
    (plain : ∀ i, Action.fitRow i ∈ actions c s → Action.askSplit i ∉ (extra c s).map splitAction) :
    let ordinary := fun r : LifecycleHoleRows.Row =>
      if (LifecycleClick.fitsInHand c s r).isEmpty then
        [if LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse then
           Action.writePattern r.hole.id else .fitRow r.hole.id]
      else (LifecycleClick.fitsInHand c s r).map (Action.typeHole r.hole.id)
    let more := s.mission.rows.flatMap fun r =>
      if LifecycleSplit.canAsk c s r ∧ LifecycleSplit.pending c s r.hole.id = [] ∧
         LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse = false then [Sum.inl r.hole.id]
      else if LifecycleSplit.canAsk c s r ∧ LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse = false then
        (LifecycleSplit.pending c s r.hole.id).map Sum.inr
      else ([] : List (SituatedSplitRow.Candidate V))
    let menu := LifecycleClick.menu s (LifecycleClick.settled s) ordinary
    let rows := menu.biUnion fun a => match a with
      | .fitRow i => {i}
      | _ => ∅
    let trial := SituatedFitRow.trialFor c fits s (requests c s) ht
    let proposals := SituatedSplitRow.trial c s fits ht hand more
    let result := if more = [] then winnersFor fits s ht (requests c s) trial
      else (tied s ht proposals).image (translate (extendedAction fits (requests c s) more.toFinset))
    let order := (s.mission.rows.flatMap fun r =>
      if LifecycleClick.settled s r then [] else
        (if LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id "") then ordinary r else []) ++
        (if LifecycleClick.canFill s r r.hole.id then [.attemptFill r.hole.id] else [])) ++
      more.map splitAction
    let m := menu.filter fun a => a = .stop ∨ ∃ i, a = .attemptFill i
    let holes := (Finset.univ.filter fun a : ↥m =>
      ∀ b : ↥m, LifecycleClick.holeScore s m a ≤ LifecycleClick.holeScore s m b).image Subtype.val
    let writing := if ∃ a ∈ menu, (∃ i, a = .fitRow i) ∨ ∃ i k, a = .typeHole i k then ∅
      else menu.filter fun a => ∃ i, a = .writePattern i
    let last := (first order holes).getD .stop
    let options := result.biUnion fun u => match u with | none => ∅ | some a => {a}
    requests c s = rows ∧ SituatedFitRow.trial c fits s ht hand = trial ∧
    winners c fits s ht hand = result ∧ holeTies c s = holes ∧
    choose c fits s ht hand = (if delivered s then .done else
      (first order options).getD (if last = .stop then (first order writing).getD .stop else last)) := by
  dsimp only
  obtain ⟨menu,more⟩ := oldEntries c s h full
  have ord := show ordered c s = (s.mission.rows.flatMap fun r =>
      if LifecycleClick.settled s r then [] else
        (if LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id "") then (if (LifecycleClick.fitsInHand c s r).isEmpty then
        [if LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse then
           Action.writePattern r.hole.id else .fitRow r.hole.id]
      else (LifecycleClick.fitsInHand c s r).map (Action.typeHole r.hole.id)) else []) ++
        (if LifecycleClick.canFill s r r.hole.id then [.attemptFill r.hole.id] else [])) ++
      (s.mission.rows.flatMap fun r =>
      if LifecycleSplit.canAsk c s r ∧ LifecycleSplit.pending c s r.hole.id = [] ∧
         LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse = false then [Sum.inl r.hole.id]
      else if LifecycleSplit.canAsk c s r ∧ LifecycleClick.needsWrite r.hole.id c.textHash s.trail.reverse = false then
        (LifecycleSplit.pending c s r.hole.id).map Sum.inr
      else ([] : List (SituatedSplitRow.Candidate V))).map splitAction from by
    unfold ordered
    rw [beforeFit_old,more]
    case none =>
      intro i fit
      exact plain i (Finset.mem_insert_of_mem (List.mem_toFinset.mpr fit))
    congr 1
    apply List.flatMap_congr
    intro r hr
    rw [LifecycleClick.oldOffer c s r (h r hr).1 (full r hr)]
  refine ⟨?_,rfl,?_,?_,?_⟩
  · rw [requests,menu]; rfl
  · rw [← more]
    rfl
  · rw [← menu]
    rfl
  · rw [← ord,← more,← menu]
    rfl

theorem firstMiss {xs : List Action} {set : Finset Action} (h : first xs set = none)
    {a : Action} (ha : a ∈ xs) : a ∉ set := by
  simpa using List.find?_eq_none.mp h a ha

theorem planNonempty (hand : InHand c fits s) : (winners c fits s ht hand).Nonempty := by
  unfold winners
  split
  case isFalse => exact (someMove s ht _).image _
  unfold ordinaryWinners
  cases SituatedFitRow.trial c fits s ht hand with
  | inl t => exact (someMove s ht t).image _
  | inr t => exact (someMove s ht t).image _

theorem planKind (hand : InHand c fits s) {a : Action} (h : some a ∈ winners c fits s ht hand) (plain : extra c s = []) :
    (∃ i, a = .fitRow i) ∨ ∃ i : SituatedMissionTrial.I fits, a = typing fits i := by
  rw [ordinaryTrial c fits s ht hand plain] at h
  cases e : SituatedFitRow.trial c fits s ht hand <;>
    rw [e,winnersFor] at h <;> obtain ⟨u,_,eq⟩ := Finset.mem_image.mp h <;>
    cases u <;> try contradiction
  · exact Or.inr ⟨_,Option.some.inj eq.symm⟩
  · rename_i i _
    cases i with
    | inl j => exact Or.inr ⟨j,Option.some.inj eq.symm⟩
    | inr j => exact Or.inl ⟨j.val,Option.some.inj eq.symm⟩

theorem winnerWorks (hand : InHand c fits s) {a : Action} (h : some a ∈ winners c fits s ht hand) :
    a ≠ .stop ∧ ∀ i, a ≠ .attemptFill i := by
  by_cases plain : extra c s = []
  · rcases planKind c fits s ht hand h plain with ⟨i,rfl⟩|⟨i,rfl⟩ <;> simp [typing]
  · rw [winners,if_neg plain] at h
    obtain ⟨u,_,eq⟩ := Finset.mem_image.mp h
    cases u with
    | handOver => contradiction
    | addJoining j => exact j.elim
    | addSquare i =>
      cases eq
      cases i with
      | inl i => cases i <;> simp [extendedAction,typing]
      | inr i => obtain ⟨i,hi⟩ := i; cases i <;> simp [extendedAction,splitAction]

theorem handChosen (hand : InHand c fits s)
    (miss : first (ordered c s) (additions c fits s ht hand) = none) :
    winners c fits s ht hand = {none} := by
  have only (u) (h : u ∈ winners c fits s ht hand) : u = none := by
    cases u with
    | none => rfl
    | some a =>
      have ne := (winnerWorks c fits s ht hand h).1
      exact (firstMiss miss (covered c s (planOffered c fits s ht hand h) ne)
        ((addition c fits s ht hand a).mpr h)).elim
  obtain ⟨u,h⟩ := planNonempty c fits s ht hand
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨only u h ▸ h,only⟩

theorem handReturns (h : handOver c s = .stop) : SituatedHandOver.attempts c s = ∅ := by
  apply noAttempt c s
  cases e : first (ordered c s) (holeTies c s) with
  | none =>
    obtain ⟨a,ha⟩ := holeNonempty c s
    by_cases stop : a = .stop
    · exact stop ▸ ha
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    exact (firstMiss e (covers c s (Finset.mem_filter.mp u.property).1 stop) ha).elim
  | some a =>
    simp [handOver,e] at h
    split at h
    · subst a; exact member e
    · contradiction

theorem returns (hand : InHand c fits s) (h : choose c fits s ht hand = .stop) :
    winners c fits s ht hand = {none} ∧ SituatedHandOver.attempts c s = ∅ := by
  unfold choose at h
  split at h
  · contradiction
  cases e : first (ordered c s) (additions c fits s ht hand) with
  | none => exact ⟨handChosen c fits s ht hand e,handReturns c s (by simpa [e] using h)⟩
  | some a =>
    have eq : a = .stop := by simpa [e] using h
    exact ((winnerWorks _ _ _ _ hand ((addition c fits s ht hand a).mp (member e))).1 eq).elim

theorem handOffered : handOver c s ∈ actions c s := by
  have stop : Action.stop ∈ actions c s := (Finset.mem_filter.mp (idle c s)).1
  unfold handOver
  dsimp only
  split
  · cases e : first (ordered c s) (writes c s) with
    | none => exact stop
    | some a =>
      have h := member e
      unfold writes at h
      split at h
      · simp at h
      · exact (Finset.mem_filter.mp h).1
  · cases e : first (ordered c s) (holeTies c s) with
    | none => exact stop
    | some a =>
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (member e)
      exact (Finset.mem_filter.mp u.property).1

theorem offered (hand : InHand c fits s) :
    choose c fits s ht hand = .done ∨ choose c fits s ht hand ∈ planMenu c s := by
  unfold choose
  split
  · exact Or.inl rfl
  · right
    cases e : first (ordered c s) (additions c fits s ht hand) with
    | none => exact Finset.mem_union_left _ (handOffered c s)
    | some a => exact planOffered c fits s ht hand ((addition c fits s ht hand a).mp (member e))

theorem oneFit (hand : InHand c fits s) (i : SituatedMissionTrial.I fits)
    (one : ∀ j, j = i) (noRequests : requests c s = ∅) (plain : extra c s = [])
    (openMission : delivered s = false) (work : typing fits i ∈ additions c fits s ht hand) :
    choose c fits s ht hand = typing fits i := by
  unfold choose
  rw [if_neg (by simp [openMission])]
  cases e : first (ordered c s) (additions c fits s ht hand) with
  | none =>
    have h := (addition c fits s ht hand _).mp work
    simp [handChosen c fits s ht hand e] at h
  | some a =>
    rcases planKind c fits s ht hand ((addition c fits s ht hand a).mp (member e)) plain with
      ⟨k,rfl⟩|⟨j,rfl⟩
    · have h := (SituatedFitRow.offered c s k).mpr
        (by simpa [ordinaryMenu c s plain] using planOffered c fits s ht hand ((addition c fits s ht hand _).mp (member e)))
      simp [noRequests] at h
    · rw [one j]; rfl

theorem holeOrder (t : SavedOn V) (cost : s.current = t.current) (perm : s.mission.rows.Perm t.mission.rows)
    (same : s.mission.wantOf = t.mission.wantOf) (held : finish s = finish t)
    (trail : s.trail = t.trail)
    (waiting : ∀ r ∈ s.mission.rows, LifecycleClick.waits s r ↔ LifecycleClick.waits t r)
    (credit : ∀ r ∈ s.mission.rows, LifecyclePlanBoundary.credited s.mission r ↔ LifecyclePlanBoundary.credited t.mission r) (unique : (s.mission.rows.map (·.hole.id)).Nodup) :
    holeTies c s = holeTies c t := by
  have menu := SituatedFitRow.sameMenu c s t perm same held trail waiting credit
  have priors := SituatedHandOver.permPrior s t perm
    (congrArg (fun x => x.bind (·.chances)) cost) unique
  unfold holeTies
  rw [show holeMenu c s = holeMenu c t by simp [holeMenu,menu]]
  simp only [LifecycleClick.holeScore,priors,cost]

namespace Example
open SituatedFitRow.Example

theorem freshShape (work : Action.fitRow "initial" ∈ additions view noneYet fresh ht freshFits) :
    choose view noneYet fresh ht freshFits = .fitRow "initial" := by
  unfold choose
  rw [if_neg (by simp [fresh,LifecycleClick.freshOpen])]
  cases e : first (ordered view fresh) (additions view noneYet fresh ht freshFits) with
  | none =>
    have h := (addition view noneYet fresh ht freshFits _).mp work
    simp [handChosen view noneYet fresh ht freshFits e] at h
  | some a =>
    have h := (addition view noneYet fresh ht freshFits _).mp (member e)
    have plain : extra view fresh = [] := noExtra _ _ (fun r _ => LifecycleSplit.noEarlyAsk _ _ _ _)
    rcases planKind view noneYet fresh ht freshFits h plain with ⟨k,rfl⟩|⟨i,rfl⟩
    · have p := (SituatedFitRow.offered view fresh k).mpr
        (by simpa [ordinaryMenu view fresh plain] using planOffered view noneYet fresh ht freshFits h)
      simp [freshRequest] at p
      rw [p]; rfl
    · exact Fin.elim0 i

open LifecycleClick (seen fitted catalogue pattern key state)

theorem oneInHand (x : LifecycleStart.StartInput) (q : String) :
    InHand (seen x) (catalogue x) (fitted x q) := by
  rw [LifecycleClick.fittedOne]
  let l : List LifecycleClick.Entry := [.fitted (LifecycleClick.note (pattern x) q) .fits (some ∅)]
  have ok := LifecycleClick.eligible x l (by simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments,l])
  have named : LifecycleClick.heldFit (seen x) (state x .untyped (1/2) l) "initial" (pattern x) q :=
    ⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys]⟩,by simp [state,l,seen,LifecycleClick.samples],by simp [LifecycleClick.refused,state,l]⟩
  have menu : actions (seen x) (state x .untyped (1/2) l) = {.typeHole "initial" (key (pattern x)),.stop} := by
    have single : LifecycleClick.offer (seen x) (state x .untyped (1/2) l) (LifecycleStart.row x) =
        [.typeHole "initial" (key (pattern x))] := by
      have one := LifecycleClick.lastFit (seen x) (s := state x .untyped (1/2) l)
        (r := LifecycleStart.row x) named ok [] rfl (by simp)
      have full := LifecycleClick.fullFit _ (s := state x .untyped (1/2) l) (r := LifecycleStart.row x)
        named ok (by rw [LifecycleClick.missing,Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_univ _)
      rw [LifecycleClick.offer,LifecycleClick.oneKey _ _ _ _ one full,if_pos full]; rfl
    have noFill : ¬ LifecycleClick.canFill (state x .untyped (1/2) l) (LifecycleStart.row x) (LifecycleStart.row x).hole.id := by
      intro h
      obtain ⟨_,eq⟩ := h.2.2.2.1
      cases eq
    simp only [actions,LifecycleClick.menu]
    rw [show (state x .untyped (1/2) l).mission.rows = [LifecycleStart.row x] from rfl]
    simp only [List.flatMap_cons,List.flatMap_nil]
    rw [if_neg noFill]
    simp [LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,
      LifecycleStart.row,LifecycleStart.start,LifecycleHoleWork.CanWork,
      LifecycleHoleRows.Available] at single ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) single).trans (Finset.pair_comm _ _)
  refine ⟨?_,?_,?_,?_⟩
  · intro j
    fin_cases j
    exact ⟨LifecycleStart.row x,ok,by rw [menu]; simp [LifecycleClick.catalogue,LifecycleClick.single,LifecycleStart.row]⟩
  · intro id k h
    rw [menu] at h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨⟨0,by simp [LifecycleClick.catalogue,LifecycleClick.single]⟩,rfl,rfl⟩
  · intro i
    fin_cases i
    exact ⟨q,named,Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)⟩
  · intro i j _
    fin_cases i; fin_cases j; rfl

end Example
end
noncomputable section
namespace SharedName
open LifecycleClick LifecycleSplit SituatedSplitRow
open LifecycleHoleContext LifecycleHoleRows

abbrev F := Fin 4
def typedRow (id : String) : Row :=
  let r := LifecycleStart.row LifecycleStart.Example.single
  {r with hole := {r.hole with id, typing := .typed id}}
def a := typedRow "A"
def b := typedRow "B"
def want (id : String) : Finset F := if id = "A" then {0,1} else {2,3}
def report (id : String) : EntryOn F := .notDone id id "agent" "needs work" id (9/10) (1/2) [] "hash"
def startSave : SavedOn F :=
  let t := LifecycleClick.fresh LifecycleStart.Example.single (0 : F)
  ⟨{t.mission with rows := [a,b], wantOf := want},[report "A",report "B"],[],none⟩
def part (id : String) (x : F) (share : ℚ) (needs : List String := []) : LifecycleSplit.Part F :=
  ⟨id,id,.agent "agent",{x},share,none,none,none,needs⟩
def draft (r : Row) (ps : List (LifecycleSplit.Part F)) : Proposal F :=
  ⟨r,"author","Combine",none,ps,"Both",some (LifecycleSplit.Example.pattern r 0 (want r.hole.id),.fits),
    fun _ => .mission,r.hole.id,[],""⟩
def left := draft a [part "X" 0 (3/4),part "Y" 1 (2/3)]
def right := draft b [part "Z" 2 (3/4),part "X" 3 (2/3) ["Z"]]
def view : ViewOn F := ⟨"Both","hash",samples [("split","split-v1")]⟩
def firstSave : SavedOn F := {startSave with trail := startSave.trail ++ [.proposals "A" "hash" [left]]}
def both : SavedOn F := {firstSave with trail := firstSave.trail ++ [.proposals "B" "hash" [right]]}

theorem questions (t : SavedOn F) (rows : t.mission.rows = [a,b]) (goals : t.mission.wantOf = want)
    (facts : t.mission.stated.holds = ∅)
    (log : t.trail = startSave.trail ∨ t.trail = firstSave.trail ∨ t.trail = both.trail) :
    canAsk view t a ∧ canAsk view t b := by
  rcases log with log|log|log <;>
  constructor <;> apply Or.inr <;>
    simp [workerReady,canFill,Available,waitingNeed,settled,finish,reported,workerHistory,view,rows,goals,facts,log,both,
      firstSave,startSave,report,a,b,typedRow,LifecycleStart.row,LifecycleStart.Example.single,
      LifecycleStart.Example.text, LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
      contextOf,Filled,want,Finset.subset_iff] <;>
    first | exact ⟨1,fun _ => rfl⟩ | exact ⟨3,fun _ => rfl⟩

theorem firstBatch : draftBatch view startSave a [left] := by
  refine ⟨⟨(questions startSave rfl rfl rfl (.inl rfl)).1,?_,rfl,?_⟩,by simp,by simp,by decide,?_⟩
  · simp [pending,startSave,report]
  · simp [LifecycleClick.closed,startSave,report]
  intro p hp
  rw [List.mem_singleton.mp hp]
  refine ⟨by decide,rfl,by simp [unreviewed,left,draft,part],by simp [reviewedName,startSave,report],
    ⟨rfl,_,_,rfl,⟨rfl,rfl,by simp [view,samples,LifecycleSplit.Example.pattern]⟩,rfl⟩,?_⟩
  refine ⟨typedParent _ _ ⟨by simp [startSave,left,draft],rfl⟩
    (by simp [namesPresent,startSave,a,b,typedRow,LifecycleStart.row]),
    rfl,?_,by decide,by decide,by simp [startSave,a,b,typedRow],by decide,by decide,by decide,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [before,left,draft,part,a,typedRow,LifecycleStart.row]
  · simp [left,draft,part,used,mentioned,startSave,report,Ledger.splits,a,b,typedRow,want]
    norm_num [LifecycleStart.row]
    decide
  · intro v hv
    fin_cases v <;> simp [left,draft,part,startSave,want,a,typedRow] at hv ⊢
  · rw [show before left = 1/2 by norm_num [before,left,draft,part],show left.parts.length = 2 from rfl,
      LifecycleSplit.Example.halfShares]
    rfl
  · refine LifecycleSplit.Example.exampleFit _ _ 0 {0,1} rfl rfl rfl rfl
      (by simp [left,draft,a,typedRow,Filled]) ?_ ?_ rfl
    · intro sub
      have h := LifecycleFirstFit.factsHeld.mp (sub (show (0:F) ∈ {0,1} by simp))
      simp [startSave,a,b,typedRow,LifecycleClick.fresh,LifecyclePlanBoundary.freeCredit, LifecycleStart.row,Filled] at h
    · intro v _
      fin_cases v <;> simp [left,draft,part] at *
  · simp [left,draft,part,BuiltOK]
  · simp [left,draft,a,typedRow,LifecycleStart.row]
  · simp [left,draft,part]
  · apply noSpare
    · simp [reservedNames,startSave]
    · simp [rowFacts,startSave,left,draft,a,b,part,typedRow,want,LifecycleClick.fresh]

theorem secondBatch : draftBatch view firstSave b [right] := by
  refine ⟨⟨(questions firstSave rfl rfl rfl (.inr (.inl rfl))).2,?_,by simp [needsWrite,firstSave,startSave,report],?_⟩,by simp,by simp,by decide,?_⟩
  · simp [pending,firstSave,startSave,report,b,typedRow]
  · simp [LifecycleClick.closed,firstSave,startSave,report]
  intro p hp
  rw [List.mem_singleton.mp hp]
  refine ⟨by decide,rfl,by simp [unreviewed,right,draft,part],by simp [reviewedName,firstSave,startSave,report],
    ⟨rfl,_,_,rfl,⟨rfl,rfl,by simp [view,samples,LifecycleSplit.Example.pattern]⟩,rfl⟩,?_⟩
  refine ⟨typedParent _ _ ⟨by simp [firstSave,startSave,right,draft],rfl⟩
    (by simp [namesPresent,firstSave,startSave,a,b,typedRow,LifecycleStart.row]),
    rfl,?_,by decide,by decide,by simp [firstSave,startSave,a,b,typedRow],by decide,by decide,by decide,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · norm_num [before,right,draft,part,b,typedRow,LifecycleStart.row]
  · simp [right,draft,part,used,mentioned,firstSave,startSave,report,Ledger.splits,left,a,b,typedRow,want]
    norm_num [LifecycleStart.row]
    decide
  · intro v hv
    fin_cases v <;> simp [right,draft,part,firstSave,startSave,want,b,typedRow] at hv ⊢
  · rw [show before right = 1/2 by norm_num [before,right,draft,part],show right.parts.length = 2 from rfl,
      LifecycleSplit.Example.halfShares]
    rfl
  · refine LifecycleSplit.Example.exampleFit _ _ 0 {2,3} rfl rfl rfl rfl
      (by simp [right,draft,b,typedRow,Filled]) ?_ ?_ rfl
    · intro sub
      have h := LifecycleFirstFit.factsHeld.mp (sub (show (2:F) ∈ {2,3} by simp))
      simp [firstSave,startSave,a,b,typedRow,LifecycleClick.fresh,LifecyclePlanBoundary.freeCredit,LifecycleStart.row,Filled] at h
    · intro v _
      fin_cases v <;> simp [right,draft,part] at *
  · simp [right,draft,part,BuiltOK]
  · simp [right,draft,b,typedRow,LifecycleStart.row]
  · simp [right,draft,part]
  · apply noSpare
    · simp [reservedNames,firstSave,startSave]
    · simp [rowFacts,firstSave,startSave,right,draft,a,b,part,typedRow,want,LifecycleClick.fresh]

theorem saved :
    LifecycleClick.apply view startSave (.askSplit "A") (.proposals [left]) = firstSave ∧
    LifecycleClick.apply view firstSave (.askSplit "B") (.proposals [right]) = both := by
  constructor
  · rw [LifecycleClick.apply,askReply,if_pos ⟨a,rfl,firstBatch⟩]
    rfl
  · rw [LifecycleClick.apply,askReply,if_pos ⟨b,rfl,secondBatch⟩]
    rfl

theorem sharesHere : LifecycleSplit.sharesMatch both left ∧ LifecycleSplit.sharesMatch both right := by
  exact ⟨(firstBatch.2.2.2.2 left (by simp)).2.2.2.2.2.shares,
    (secondBatch.2.2.2.2 right (by simp)).2.2.2.2.2.shares⟩

theorem offers : extra view both = [.inr left,.inr right] := by
  obtain ⟨x,y⟩ := questions both rfl rfl rfl (.inr (.inr rfl))
  have p : pending view both "A" = [left] := by
    simp [pending,both,firstSave,startSave,view,report,reviewedName,left,draft,a,typedRow]
    refine ⟨sharesHere.1,?_,(firstBatch.2.2.2.2 left (by simp)).2.2.2.2.2.available⟩
    simp [used,mentioned,Ledger.splits,b,typedRow,part]
  have q : pending view both "B" = [right] := by
    simp [pending,both,firstSave,startSave,view,report,reviewedName,right,draft,b,typedRow]
    refine ⟨sharesHere.2,?_,(secondBatch.2.2.2.2 right (by simp)).2.2.2.2.2.available⟩
    simp [used,mentioned,Ledger.splits,a,typedRow,part]
  have ra : pending view both a.hole.id = [left] := p
  have rb : pending view both b.hole.id = [right] := q
  have wa : needsWrite a.hole.id view.textHash both.trail.reverse = false := rfl
  have wb : needsWrite b.hole.id view.textHash both.trail.reverse = false := rfl
  rw [extra,show both.mission.rows = [a,b] from rfl]
  simp [askNow,x,y,ra,rb,wa,wb]

def cat : Catalogue F := []
def rs := requests view both
def ps := (extra view both).toFinset
abbrev E := SituatedSplitRow.Entry cat rs ps
def l : E := .inr ⟨.inr left,by simp [ps,offers]⟩
def r : E := .inr ⟨.inr right,by simp [ps,offers]⟩

theorem singleReviews : allowed view both cat rs ps {l} ∅ ∧ allowed view both cat rs ps {r} ∅ := by
  simp [allowed,l,r,readyEntry,SituatedSplitRow.sharesMatch,sharesHere.1,sharesHere.2]

theorem oldPair : oldAllowed view both cat rs ps {l,r} ∅ := by
  simp [oldAllowed,owner,yields,rowId,parent,l,r,readyEntry,SituatedSplitRow.sharesMatch,
    left,right,draft,a,b,typedRow,both,firstSave,startSave,want,Finset.ext_iff]
  exact ⟨sharesHere,⟨0,by decide⟩,⟨2,by decide⟩⟩

theorem noPair {sq : Finset E} (ok : allowed view both cat rs ps sq ∅) (hl : l ∈ sq) (hr : r ∈ sq) :
    False := by
  have eq := onePerName view both cat rs ps ok hl hr (x := "X")
    (by simp [partNames,left,draft,part]) (by simp [partNames,right,draft,part])
  have same := congrArg (fun i => SituatedSplitRow.rowId i.val) eq
  exact (by decide : "A" ≠ "B") same

/-- Even with distinct names, the saved parent of A still names B.
Installing B first and then A copies B into the child's needs. -/
def dependent := {left with parent := {a with needs := some ["B"]}}
def distinct := draft b [part "Z" 2 (3/4),part "W" 3 (2/3) ["Z"]]
def waiting := {both with mission := {both.mission with rows := [dependent.parent,b]}}
theorem crossNeeds :
    ((installAll waiting [.inr dependent,.inr distinct]).mission.rows.map Row.needs) =
      [some ["Z","W"],some ["Z","W"],some [],some ["Z"]] ∧
    ((installAll waiting [.inr distinct,.inr dependent]).mission.rows.map Row.needs) =
      [some ["B"],some ["B"],some [],some ["Z"]] := by
  constructor <;> rfl

/-- The earlier draft for A no longer matches the row with the new
need. Its historical entry is still there and the same draft is
pending again when the row returns unchanged. -/
theorem suspended : left ∉ pending view waiting "A" ∧ left ∈ pending view both "A" := by
  constructor
  · intro h
    obtain ⟨⟨row,hr,hit⟩,_⟩ := LifecycleSplit.stillAvailable h
    have rows : row ∈ [dependent.parent,b] := hr.1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rows
    rcases rows with rfl|rfl <;> simp [parentOn,dependent,left,draft,a,b,typedRow,LifecycleStart.row] at hit
  · have first : pending view both "A" = [left] := by
      simp [pending,both,firstSave,startSave,view,report,reviewedName,left,draft,a,typedRow]
      refine ⟨sharesHere.1,?_,(firstBatch.2.2.2.2 left (by simp)).2.2.2.2.2.available⟩
      simp [used,mentioned,Ledger.splits,b,typedRow,part]
    rw [first]
    exact List.mem_singleton_self _

theorem noCross (proposals : Finset (Candidate F)) (sq : Finset (Entry cat rs proposals))
    (ok : allowed view waiting cat rs proposals sq ∅)
    (i j : ↥proposals) (hi : Sum.inr i ∈ sq) (hj : Sum.inr j ∈ sq)
    (first : i.val = .inr dependent) (second : j.val = .inr distinct) : False := by
  have dep : related cat rs proposals (.inr i) (.inr j) := by
    simp only [related,first,second,dependsOn]
    exact List.mem_singleton_self _
  have eq := congrArg Subtype.val (Sum.inr.inj (ok.2.2 _ hi _ hj (.inr (.inr (.inr dep)))))
  rw [first,second] at eq
  have bad := congrArg (fun p => p.parent.hole.id) (Sum.inr.inj eq)
  exact (by decide : "A" ≠ "B") bad

end SharedName
end
end DarkTower.WarMachine.SituatedNextMove
