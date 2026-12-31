import DarkTower.WarMachine.SituatedFitRow

/-! # The next move of a situated mission

Read the first move of SituatedFitRow.trial at the three-step horizon of
SituatedTypingFirstMove. Hand-over uses LifecycleClick.trialOn with only
attempts and stop. A pattern write waits outside both trials: a row without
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

def tied {A : Type} [Fintype A] [DecidableEq A]
    (t : SituatedFitRow.ModelTrial V A 3) : Finset (Move A Empty) :=
  Finset.univ.filter (t.Selects (fun _ => (((finish s,start),none,none),none))
    t.betaPrior 0 (by decide))

theorem greatest {A : Type} [Fintype A] [DecidableEq A]
    (t : SituatedFitRow.ModelTrial V A 3) (u : Move A Empty) :
    u ∈ tied s t ↔ t.Selects (fun _ => (((finish s,start),none,none),none))
      t.betaPrior 0 (by decide) u := by simp [tied]

theorem someMove {A : Type} [Fintype A] [DecidableEq A]
    (t : SituatedFitRow.ModelTrial V A 3) : (tied s t).Nonempty := by
  letI : Nonempty (Move A Empty) := ⟨.handOver⟩
  obtain ⟨u,h⟩ := t.exists_selects (fun _ => (((finish s,start),none,none),none))
    t.betaPrior 0 (by decide)
  exact ⟨u,(greatest s t u).mpr h⟩

def typing (i : SituatedMissionTrial.I fits) : Action :=
  .typeHole (fits.get i).1.rowId (LifecycleClick.key (fits.get i).1)

def translate {A : Type} (f : A → Action) : Move A Empty → Option Action
  | .addSquare i => some (f i)
  | .addJoining j => j.elim
  | .handOver => none

/-- None in this set is hand-over, before the hole trial has been run. -/
def winnersFor (rs : Finset String) :
    (SituatedFitRow.ModelTrial V (SituatedMissionTrial.I fits) 3 ⊕
      SituatedFitRow.ModelTrial V (Entry fits rs) 3) → Finset (Option Action)
  | .inl t => (tied s t).image (translate (typing fits))
  | .inr t => (tied s t).image (translate (Sum.elim (typing fits) (fun i => .fitRow i.val)))

def winners (hand : InHand c fits s) :=
  winnersFor fits s (requests c s) (SituatedFitRow.trial c fits s (by decide) hand)

theorem named (hand : InHand c fits s) (i : SituatedMissionTrial.I fits) :
    typing fits i ∈ actions c s := by
  obtain ⟨r,e,h⟩ := hand.1 i
  simpa [typing, e.fit.2.2.1.2.1] using h

theorem planOffered (hand : InHand c fits s) {a : Action}
    (h : some a ∈ winners c fits s hand) : a ∈ actions c s := by
  unfold winners at h
  cases e : SituatedFitRow.trial c fits s (by decide : 2 ≤ 3) hand with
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

theorem order (t : SavedOn V) (perm : s.mission.rows.Perm t.mission.rows)
    (same : s.mission.wantOf = t.mission.wantOf) (held : finish s = finish t)
    (trail : s.trail = t.trail)
    (waiting : ∀ r ∈ s.mission.rows, LifecycleClick.waits s r ↔ LifecycleClick.waits t r) (first : InHand c fits s) (second : InHand c fits t)
    (unique : (s.mission.rows.map (·.hole.id)).Nodup) :
    winners c fits s first = winners c fits t second := by
  have ids : requests c s = requests c t := by
    simp [requests,SituatedFitRow.sameMenu c s t perm same held trail waiting]
  have eq := SituatedFitRow.order c fits s (by decide : 2 ≤ 3) t perm same held trail waiting first second unique
  unfold winners SituatedFitRow.trial
  generalize hs : requests c s = rs
  generalize ht : requests c t = rt
  rw [hs,ht] at ids
  subst rt
  have trials : SituatedFitRow.trialFor c fits s rs (by decide : 2 ≤ 3) =
      SituatedFitRow.trialFor c fits t rs (by decide : 2 ≤ 3) := by
    unfold SituatedFitRow.trial at eq
    rw [hs,ht] at eq
    exact eq_of_heq eq
  rw [trials]
  cases SituatedFitRow.trialFor c fits t rs (by decide : 2 ≤ 3) <;>
    simp [winnersFor,tied,held]

def holeMenu := (actions c s).filter fun a => a = .stop ∨ ∃ i, a = .attemptFill i

theorem idle : Action.stop ∈ holeMenu c s := by simp [holeMenu,actions,LifecycleClick.menu]

def holeTies :=
  (Finset.univ.filter fun a : ↥(holeMenu c s) =>
    ∀ b : ↥(holeMenu c s), LifecycleClick.scoreOn s (holeMenu c s) a ≤
      LifecycleClick.scoreOn s (holeMenu c s) b).image Subtype.val

theorem holeNonempty : (holeTies c s).Nonempty := by
  letI : Nonempty ↥(holeMenu c s) := ⟨⟨_,idle c s⟩⟩
  obtain ⟨a,_,h⟩ := Finset.exists_min_image Finset.univ
    (LifecycleClick.scoreOn s (holeMenu c s)) Finset.univ_nonempty
  exact ⟨a.val,Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun b => h b (Finset.mem_univ _)⟩,rfl⟩⟩

theorem sameScore (a : ↥(holeMenu c s)) :
    LifecycleClick.scoreOn s (holeMenu c s) a =
      LifecycleClick.G c s ⟨a.val,(Finset.mem_filter.mp a.property).1⟩ := by
  simp [LifecycleClick.G,LifecycleClick.scoreOn,Trial.expectedFreeEnergy,
    DarkTower.AIF.expectedFreeEnergy,horizonEFE_one,stepTerm,
    Trial.noveltyFrom,Trial.noveltyStep,LifecycleClick.trialOn,stepRisk,
    stepAmbiguity,predictedOutcome,rolloutState,
    policySeq,restOfPolicy,planningModel,rowEntropy,
    LifecycleClick.forecast,initialBeliefAsBelief,Trial.beliefUnder]
  rfl

theorem holeSelected (a : ↥(holeMenu c s))
    (h : ∀ b, LifecycleClick.scoreOn s (holeMenu c s) a ≤ LifecycleClick.scoreOn s (holeMenu c s) b) :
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
  exact mul_le_mul_of_nonneg_left (h b)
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

def ordered := s.mission.rows.flatMap fun r =>
  if LifecycleClick.settled s r then [] else
    (if LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id "") then
      LifecycleClick.offer c s r else []) ++
    (if LifecycleClick.canFill s r r.hole.id then [.attemptFill r.hole.id] else [])

theorem covers {a : Action} (h : a ∈ actions c s) (ne : a ≠ .stop) :
    a ∈ ordered c s := by
  simpa [actions,LifecycleClick.menu,ordered,ne] using h

def first (xs : List Action) (set : Finset Action) :=
  xs.find? fun a => decide (a ∈ set)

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
  (winners c fits s hand).biUnion fun u => match u with | none => ∅ | some a => {a}

theorem addition (hand : InHand c fits s) (a : Action) :
    a ∈ additions c fits s hand ↔ some a ∈ winners c fits s hand := by
  rw [additions,Finset.mem_biUnion]
  constructor
  · rintro ⟨u,hu,ha⟩
    cases u with
    | none => simp at ha
    | some b => simp at ha; subst a; exact hu
  · exact fun h => ⟨_,h,by simp⟩

def choose (hand : InHand c fits s) : Action :=
  if delivered s then .done else
    (first (ordered c s) (additions c fits s hand)).getD (handOver c s)

theorem firstMiss {xs : List Action} {set : Finset Action} (h : first xs set = none)
    {a : Action} (ha : a ∈ xs) : a ∉ set := by
  simpa using List.find?_eq_none.mp h a ha

theorem planNonempty (hand : InHand c fits s) : (winners c fits s hand).Nonempty := by
  unfold winners
  cases SituatedFitRow.trial c fits s (by decide : 2 ≤ 3) hand with
  | inl t => exact (someMove s t).image _
  | inr t => exact (someMove s t).image _

theorem planKind (hand : InHand c fits s) {a : Action} (h : some a ∈ winners c fits s hand) :
    (∃ i, a = .fitRow i) ∨ ∃ i : SituatedMissionTrial.I fits, a = typing fits i := by
  unfold winners at h
  cases e : SituatedFitRow.trial c fits s (by decide : 2 ≤ 3) hand <;>
    rw [e,winnersFor] at h <;> obtain ⟨u,_,eq⟩ := Finset.mem_image.mp h <;>
    cases u <;> try contradiction
  · exact Or.inr ⟨_,Option.some.inj eq.symm⟩
  · rename_i i _
    cases i with
    | inl j => exact Or.inr ⟨j,Option.some.inj eq.symm⟩
    | inr j => exact Or.inl ⟨j.val,Option.some.inj eq.symm⟩

theorem handChosen (hand : InHand c fits s)
    (miss : first (ordered c s) (additions c fits s hand) = none) :
    winners c fits s hand = {none} := by
  have only (u) (h : u ∈ winners c fits s hand) : u = none := by
    cases u with
    | none => rfl
    | some a =>
      have ne : a ≠ .stop := by
        rcases planKind c fits s hand h with ⟨i,rfl⟩|⟨i,rfl⟩ <;> simp [typing]
      exact (firstMiss miss (covers c s (planOffered c fits s hand h) ne)
        ((addition c fits s hand a).mpr h)).elim
  obtain ⟨u,h⟩ := planNonempty c fits s hand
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

theorem returns (hand : InHand c fits s) (h : choose c fits s hand = .stop) :
    winners c fits s hand = {none} ∧ SituatedHandOver.attempts c s = ∅ := by
  unfold choose at h
  split at h
  · contradiction
  cases e : first (ordered c s) (additions c fits s hand) with
  | none => exact ⟨handChosen c fits s hand e,handReturns c s (by simpa [e] using h)⟩
  | some a =>
    have eq : a = .stop := by simpa [e] using h
    rcases planKind c fits s hand ((addition c fits s hand a).mp (member e)) with
      ⟨i,rfl⟩|⟨i,rfl⟩ <;> simp [typing] at eq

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
    choose c fits s hand = .done ∨ choose c fits s hand ∈ actions c s := by
  unfold choose
  split
  · exact Or.inl rfl
  · right
    cases e : first (ordered c s) (additions c fits s hand) with
    | none => exact handOffered c s
    | some a => exact planOffered c fits s hand ((addition c fits s hand a).mp (member e))

theorem oneFit (hand : InHand c fits s) (i : SituatedMissionTrial.I fits)
    (one : ∀ j, j = i) (noRequests : requests c s = ∅)
    (openMission : delivered s = false) (work : typing fits i ∈ additions c fits s hand) :
    choose c fits s hand = typing fits i := by
  unfold choose
  rw [if_neg (by simp [openMission])]
  cases e : first (ordered c s) (additions c fits s hand) with
  | none =>
    have h := (addition c fits s hand _).mp work
    simp [handChosen c fits s hand e] at h
  | some a =>
    rcases planKind c fits s hand ((addition c fits s hand a).mp (member e)) with
      ⟨k,rfl⟩|⟨j,rfl⟩
    · have h := (SituatedFitRow.offered c s k).mpr
        (planOffered c fits s hand ((addition c fits s hand _).mp (member e)))
      simp [noRequests] at h
    · rw [one j]; rfl

theorem holeOrder (t : SavedOn V) (perm : s.mission.rows.Perm t.mission.rows)
    (same : s.mission.wantOf = t.mission.wantOf) (held : finish s = finish t)
    (trail : s.trail = t.trail)
    (waiting : ∀ r ∈ s.mission.rows, LifecycleClick.waits s r ↔ LifecycleClick.waits t r) (unique : (s.mission.rows.map (·.hole.id)).Nodup) :
    holeTies c s = holeTies c t := by
  have menu := SituatedFitRow.sameMenu c s t perm same held trail waiting
  have priors := SituatedHandOver.permPrior s t perm unique
  unfold holeTies
  rw [show holeMenu c s = holeMenu c t by simp [holeMenu,menu]]
  simp only [LifecycleClick.scoreOn,LifecycleClick.trialOn,LifecycleClick.forecast,priors]

namespace Example
open SituatedFitRow.Example

theorem freshShape (work : Action.fitRow "initial" ∈ additions view noneYet fresh freshFits) :
    choose view noneYet fresh freshFits = .fitRow "initial" := by
  unfold choose
  rw [if_neg (by simp [fresh,LifecycleClick.freshOpen])]
  cases e : first (ordered view fresh) (additions view noneYet fresh freshFits) with
  | none =>
    have h := (addition view noneYet fresh freshFits _).mp work
    simp [handChosen view noneYet fresh freshFits e] at h
  | some a =>
    have h := (addition view noneYet fresh freshFits _).mp (member e)
    rcases planKind view noneYet fresh freshFits h with ⟨k,rfl⟩|⟨i,rfl⟩
    · have p := (SituatedFitRow.offered view fresh k).mpr
        (planOffered view noneYet fresh freshFits h)
      simp [freshRequest] at p
      rw [p]; rfl
    · exact Fin.elim0 i

open LifecycleClick (seen fitted catalogue pattern key state)

theorem oneInHand (x : LifecycleStart.StartInput) (q : String) :
    InHand (seen x) (catalogue x) (fitted x q) := by
  rw [LifecycleClick.fittedOne]
  let l : List LifecycleClick.Entry := [.fitted (LifecycleClick.note (pattern x) q) .fits]
  have ok := LifecycleClick.eligible x l (by simp [LifecycleFirstFit.openQuestion,LifecycleClick.judgments,l])
  have named : LifecycleClick.heldFit (seen x) (state x .untyped (1/2) l) "initial" (pattern x) q :=
    ⟨⟨rfl,rfl,by simp [seen,LifecycleClick.keys]⟩,by simp [state,l],by simp [LifecycleClick.refused,state,l]⟩
  have menu : actions (seen x) (state x .untyped (1/2) l) = {.typeHole "initial" (key (pattern x)),.stop} := by
    have single : LifecycleClick.offer (seen x) (state x .untyped (1/2) l) (LifecycleStart.row x) =
        [.typeHole "initial" (key (pattern x))] := by
      rw [LifecycleClick.offer,LifecycleClick.lastFit (seen x) (s := state x .untyped (1/2) l)
        (r := LifecycleStart.row x) named ok [] rfl (by simp)]
      rfl
    have noFill : ¬ LifecycleClick.canFill (state x .untyped (1/2) l) (LifecycleStart.row x) (LifecycleStart.row x).hole.id := by
      intro h
      obtain ⟨_,eq⟩ := h.2.2.2.1
      cases eq
    simp only [actions,LifecycleClick.menu]
    rw [show (state x .untyped (1/2) l).mission.rows = [LifecycleStart.row x] from rfl]
    simp only [List.flatMap_cons,List.flatMap_nil]
    rw [if_neg noFill]
    simp [LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecycleHoleContext.held,LifecycleHoleContext.Filled,Finset.subset_iff,state,
      LifecycleStart.row,LifecycleStart.start,LifecycleHoleWork.CanWork,
      LifecycleHoleRows.Available] at single ⊢
    exact (congrArg (fun z => insert Action.stop z.toFinset) single).trans (Finset.pair_comm _ _)
  constructor
  · intro j
    fin_cases j
    exact ⟨LifecycleStart.row x,ok,by rw [menu]; simp [LifecycleClick.catalogue,LifecycleClick.single,LifecycleStart.row]⟩
  · intro id k h
    rw [menu] at h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨⟨0,by simp [LifecycleClick.catalogue,LifecycleClick.single]⟩,rfl,rfl⟩

end Example
end
end DarkTower.WarMachine.SituatedNextMove
