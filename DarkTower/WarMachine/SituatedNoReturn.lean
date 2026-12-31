import DarkTower.WarMachine.SituatedNextMove

/-! # Hand-over with no forecast work

The comparisons here use the empty build and one addition followed by
hand-over. Only the empty build contributes to the first hand-over mass.
-/
namespace DarkTower.WarMachine.SituatedNoReturn
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyHorizon PolicyRollout
open SituatedTypingChoice (Bits S O preference entropy)
open SituatedMissionTrial.Provisional (reader)
open scoped Classical
noncomputable section

local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  {T : ℕ} (ht : 2 ≤ T)
abbrev M := Move A Empty
abbrev P := Policy (Move A Empty) T
abbrev hand : P (A := A) (T := T) := fun _ => .handOver
def add (i : A) : P (A := A) (T := T) := fun j => if j.val = 0 then .addSquare i else .handOver

omit [Fintype A] in
include ht in
theorem onlyHand {g : Finset A → Finset Empty → Prop} (p : P (T := T))
    (ok : Allowable g p) (e : p ⟨0,by omega⟩ = .handOver) : p = hand := by
  have rest (l : List (Move A Empty)) (x : Partial A Empty) (h : x.phase ≠ .building)
      (tidy : Tidy l x) : l = List.replicate l.length .handOver := by
    induction l generalizing x with
    | nil => rfl
    | cons m l ih =>
      obtain ⟨first,next⟩ := tidy
      cases m with
      | addSquare _ => exact (h first.1).elim
      | addJoining j => exact j.elim
      | handOver =>
        have after : (step .handOver x).phase ≠ .building := by cases hp : x.phase <;> simp [step,hp]
        rw [ih _ after next,List.length_cons,List.replicate_succ,List.length_replicate]
  obtain ⟨n,rfl⟩ : ∃ n, T = n + 2 := ⟨T-2,by omega⟩
  change p 0 = .handOver at e
  have tidy := ok.2.1
  rw [List.ofFn_succ,tidy_cons,e] at tidy
  apply List.ofFn_injective
  unfold hand
  rw [List.ofFn_succ,e,rest _ _ (by simp [step,start]) tidy.2, List.ofFn_const]
  simp [List.replicate_succ]

omit [Fintype A] in
include ht in
theorem supported (g : Finset A → Finset Empty → Prop)
    (empty : g ∅ ∅) (i : A) (one : g {i} ∅) :
    Allowable g (hand (T := T)) ∧ Allowable g (add (T := T) i) := by
  obtain ⟨n,rfl⟩ : ∃ n, T = n + 2 := ⟨T-2,by omega⟩
  constructor
  · let p := step (.handOver : Move A Empty) start
    have h := run_of_not_building (List.replicate (n+1) .handOver) p (by simp [p,step,start])
    have eq : stateOf (hand (A := A) (T := n+2)) = run (List.replicate (n+1) .handOver) p := by
      unfold hand
      rw [stateOf,List.ofFn_succ,run_cons,List.ofFn_const]
    refine ⟨by rw [HandsOver,eq]; exact h.2.2,?_,?_⟩
    · unfold hand; rw [List.ofFn_const]; exact tidy_replicate_handOver _ _
    · rw [built,eq,h.1,h.2.1]; exact empty
  · have eq : List.ofFn (add (T := n+2) i) =
        .addSquare i :: .handOver :: List.replicate n .handOver := by
      rw [List.ofFn_succ,List.ofFn_succ]; simp [add,List.ofFn_const]
    have h := run_of_not_building (J := Empty) (List.replicate n .handOver)
      (step .handOver (step (.addSquare i) start)) (by simp [step,start])
    refine ⟨?_,?_,?_⟩
    · rw [HandsOver,stateOf,eq,run_cons,run_cons]; exact h.2.2
    · rw [eq]; exact ⟨⟨rfl,by simp [start]⟩,trivial,tidy_replicate_handOver _ _⟩
    · rw [built,stateOf,eq,run_cons,run_cons,h.1,h.2.1]; exact one

variable (t : SituatedFitRow.ModelTrial V A T) (x : Finset V)
def seen : ℕ → O V A Empty := fun _ => (((x,start),none,none),none)
def G (p : P (T := T)) := t.expectedFreeEnergy (seen x) p 0
def weight := extendedPolicyWeight t.betaPrior t.gen.E
  (fun p => t.freeEnergy (seen x) p 0) (G t x)

include ht in
theorem handMass (g : Finset A → Finset Empty → Prop)
    (habit : t.gen.E = buildHabit g (Habit.uniform _)) :
    t.actionMass (seen x) t.betaPrior 0 (by omega) .handOver =
      t.policyPosterior (seen x) t.betaPrior 0 hand := by
  rw [Trial.actionMass,Finset.sum_eq_single hand]
  · simp [hand]
  · intro p _ ne
    by_cases ok : Allowable g p
    · exact if_neg fun e => ne (onlyHand ht p ok e)
    · rw [policyPosterior_of_not_allowable t g (Habit.uniform _) habit _ _ _ _ ok]
      simp
  · simp

include ht in
theorem additionMass (i : A) :
    t.policyPosterior (seen x) t.betaPrior 0 (add i) ≤
      t.actionMass (seen x) t.betaPrior 0 (by omega) (.addSquare i) := by
  rw [Trial.actionMass]
  apply le_trans _ (Finset.single_le_sum (f := fun p : P (T := T) =>
    if p ⟨0,by omega⟩ = .addSquare i then t.policyPosterior (seen x) t.betaPrior 0 p else 0)
    (fun p _ => zero_le) (Finset.mem_univ (add i)))
  simp [add]

theorem weightValue (g : Finset A → Finset Empty → Prop)
    (habit : t.gen.E = buildHabit g (Habit.uniform _))
    (temp : t.betaPrior = SituatedMissionTrial.Provisional.temperature)
    (zero : ∀ p, t.freeEnergy (seen x) p 0 = 0)
    (p : P (T := T)) (ok : Allowable g p) :
    weight t x p = EReal.exp (-G t x p) := by
  unfold weight extendedPolicyWeight
  dsimp only
  rw [zero,habit, buildHabit_of_allowable _ _ _ ok,temp]
  simp [Habit.uniform,SituatedMissionTrial.Provisional.temperature,PolicyPrecision.policyPrecision]

include ht in
theorem betterMove (g : Finset A → Finset Empty → Prop)
    (habit : t.gen.E = buildHabit g (Habit.uniform _))
    (temp : t.betaPrior = SituatedMissionTrial.Provisional.temperature)
    (zero : ∀ p, t.freeEnergy (seen x) p 0 = 0)
    (finite : ∀ p, G t x p ≠ ⊥)
    (i : A) (empty : g ∅ ∅) (one : g {i} ∅)
    (better : G t x (add i) < G t x hand) :
    ¬ t.Selects (seen x) t.betaPrior 0 (by omega) .handOver := by
  have ok := supported ht g empty i one
  have eq := weightValue t x g habit temp zero
  have pos : 0 < weight t x (add i) := by
    rw [eq _ ok.2]
    have h := EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr (better.trans_le le_top))
    simpa using h
  have top : ∀ p, weight t x p ≠ ⊤ := by
    intro p
    by_cases h : Allowable g p
    · rw [eq _ h]
      have h' := EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr (bot_lt_iff_ne_bot.mpr (finite p)))
      simpa using h'.ne
    · unfold weight
      rw [habit,extendedPolicyWeight_of_not_allowable _ _ _ _ _ _ h]
      simp
  have norm : (∑ p, weight t x p) ≠ 0 :=
    (pos.trans_le (Finset.single_le_sum (f := weight t x) (fun _ _ => zero_le) (Finset.mem_univ _))).ne'
  intro win
  have h := win (.addSquare i)
  rw [handMass ht t x g habit] at h
  apply not_lt_of_ge ((additionMass ht t x i).trans h)
  change weight t x hand / (∑ p, weight t x p) < weight t x (add i) / (∑ p, weight t x p)
  apply ENNReal.div_lt_div_right norm (ENNReal.sum_ne_top.mpr (fun k _ => top k))
  rw [eq _ ok.1,eq _ ok.2]
  exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr better)

def model (q : EndPrediction V A Empty) :=
  let m := SituatedTypingChoice.extend reader x SituatedMissionTrial.Provisional.hidden (fun _ => by unfold SituatedMissionTrial.Provisional.hidden; positivity)
    SituatedMissionTrial.Provisional.total
  {m with B := situatedBuildKernel q, B_nonneg := situatedBuildKernel_nonneg _, B_rowsum := situatedBuildKernel_rowsum _}

theorem firstLaw (q : EndPrediction V A Empty) (z : S V A Empty) :
      (model x q).A z (seen x 0) * (model x q).q₀ z = (model x q).q₀ z := by
    have shape : (model x q).q₀ z = (if z.1 = x ∧ z.2.2.1 = start then
      SituatedTypingChoice.stay.mass start x z.2.1 * SituatedMissionTrial.Provisional.hidden z.2.2.2 else 0) := rfl
    rw [shape]
    split_ifs with h
    · have read : (model x q).A z (seen x 0) = 1 := by
        simp [model,SituatedTypingChoice.extend,SituatedTypingChoice.likelihood,
          Readers.situatedOpenA,Readers.fitA,Readers.reviewA,seen,SituatedTypingChoice.adequacy,
          start,noneDueMass,SituatedBuildState.start,SituatedBuildState.build,h.1,h.2]
      rw [read,one_mul]
    · exact mul_zero _
theorem firstRead (q : EndPrediction V A Empty) :
    ExactBeliefTrajectory.observationProbability (model x q).A noTransition
      (seen (A := A) x 0) (model x q).q₀ = 1 := by
  rw [ExactBeliefTrajectory.observationProbability,predictedState_noTransition]
  simp_rw [firstLaw x q]
  exact (model x q).q₀_sum

theorem zeroF (q : EndPrediction V A Empty) (hm : t.gen.model = model x q)
    (p : P (T := T)) : t.freeEnergy (seen x) p 0 = 0 := by
  cases e : t.beliefUnder (seen x) p 0 with
  | none =>
    rw [Trial.beliefUnder,bayesUpdate_eq_none_iff,hm] at e
    exact (one_ne_zero ((firstRead x q).symm.trans e)).elim
  | some b =>
    rw [Trial.freeEnergy,Trial.stepFreeEnergy_zero _ _ _ e,hm,firstRead]
    simp

theorem finiteG (hc : t.gen.C.IsCanonical) (hn : t.novelty = fun _ _ => 0)
    (p : P (T := T)) : G t x p ≠ ⊥ := by
  unfold G Trial.expectedFreeEnergy
  cases t.beliefUnder (seen x) p 0 with
  | none => simp
  | some b =>
    simp only [dif_pos t.horizon_pos,Trial.noveltyFrom,Trial.noveltyStep,hn,
      mul_zero,Finset.sum_const_zero,EReal.coe_zero,sub_zero,
      DarkTower.AIF.expectedFreeEnergy,horizonEFE]
    apply ne_of_gt
    apply lt_of_lt_of_le (show (⊥ : EReal) < 0 by simp)
    exact Finset.sum_nonneg fun i _ => stepTerm_nonneg _ _ _ _
      (t.gen.C.nonneg _) (hc _)

theorem evaluated (q : EndPrediction V A Empty) (hm : t.gen.model = model x q)
    (hn : t.novelty = fun _ _ => 0) (p : P (T := T)) :
    G t x p = horizonEFE t.gen.model t.horizon_pos p (t.gen.C.shift 0).mass := by
  have h : t.beliefUnder (seen x) p 0 = some (initialBeliefAsBelief t.gen.model) := by
    rw [Trial.beliefUnder]
    have prob := firstRead x q
    rw [← hm] at prob
    cases e : bayesUpdate t.gen.model noTransition noTransition_nonneg (seen x 0)
        (initialBeliefAsBelief t.gen.model) with
    | none => exact (one_ne_zero (prob.symm.trans ((bayesUpdate_eq_none_iff _ _ _ _ _).mp e))).elim
    | some b =>
      apply congrArg some
      have hh := bayesUpdate_eq_some _ _ _ _ _ _ e
      change ExactBeliefTrajectory.exactUpdate _ _ _ _ = _ at hh
      unfold ExactBeliefTrajectory.exactUpdate at hh
      change ExactBeliefTrajectory.observationProbability t.gen.model.A noTransition (seen x 0)
        t.gen.model.q₀ = 1 at prob
      simp only [initialBeliefAsBelief,prob,one_ne_zero,if_false,div_one,predictedState_noTransition,
        Option.some.injEq] at hh
      have law (z : S V A Empty) :
          t.gen.model.A z (seen x 0) * t.gen.model.q₀ z = t.gen.model.q₀ z := by
        rw [hm]
        exact firstLaw x q z
      have eq : b.p = t.gen.model.q₀ := hh.symm.trans (funext law)
      cases b
      simp only [initialBeliefAsBelief] at eq ⊢
      congr
  unfold G Trial.expectedFreeEnergy
  rw [h]
  simp only [dif_pos t.horizon_pos,planningModel_initial,Trial.noveltyFrom,Trial.noveltyStep,hn,
    mul_zero,Finset.sum_const_zero,EReal.coe_zero,sub_zero,DarkTower.AIF.expectedFreeEnergy]
  have eq : restOfPolicy p 0 = p := by
    funext j
    exact congrArg p (Fin.ext (Nat.zero_add _))
  rw [eq]

variable (c : LifecycleClick.ViewOn V) (fits : LifecycleFirstFit.Catalogue V)
  (s : LifecycleClick.SavedOn V)

theorem comparison (g : Finset A → Finset Empty → Prop)
    (q : EndPrediction V A Empty) (i : A) (empty : g ∅ ∅) (one : g {i} ∅)
    (lower : G (SituatedFitRow.buildTrial s q g ht) (LifecycleClick.finish s) (add i) <
      G (SituatedFitRow.buildTrial s q g ht) (LifecycleClick.finish s) hand) :
    .handOver ∉ SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s q g ht) := by
  rw [SituatedNextMove.greatest]
  exact betterMove ht _ _ g rfl rfl (zeroF _ _ q rfl)
    (finiteG _ _ (SituatedTypingChoice.preferenceSum _) rfl) i empty one lower

omit [Fintype A] in
theorem preserves (rows : Finset String) (goal : String → Finset V) (rate : String → ℝ)
    (yields : A → Finset V) (r : A → ℝ) (hr : ∀ i, 0 ≤ rate i ∧ rate i ≤ 1)
    (hq : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (p : Partial A Empty) (y z : Finset V)
    (mass : 0 < (SituatedHandOver.predict rows goal rate yields r hr hq).mass p y z) : y ⊆ z := by
  by_contra bad
  simp only [SituatedHandOver.predict] at mass
  split at mass
  · rw [SituatedHandOver.mass,Finset.sum_eq_zero] at mass
    · exact lt_irrefl _ mass
    · intro u _
      split
      · rename_i eq; subst z; exact (bad Finset.subset_union_left).elim
      · rfl
  · split at mass
    · subst z; exact bad (Finset.Subset.refl _)
    · exact lt_irrefl _ mass

/-- The outstanding comparison, isolated from the posterior and the click.
The forecast keeps held facts and leaves an empty build unchanged. -/
def ScoreOrder : Prop :=
  ∀ {B : Type} [Fintype B] [DecidableEq B] (g : Finset B → Finset Empty → Prop)
      (q : EndPrediction V B Empty), (∀ p y z, p.phase ≠ .justHanded ∨ p.squares = ∅ →
        q.mass p y z = if z = y then 1 else 0) →
      (∀ p y z, 0 < q.mass p y z → y ⊆ z) →
      ∀ i : B, G (SituatedFitRow.buildTrial s q g ht) (LifecycleClick.finish s) (add i) <
        G (SituatedFitRow.buildTrial s q g ht) (LifecycleClick.finish s) hand

theorem noHand (h : SituatedFitRow.InHand c fits s)
    (noneLeft : SituatedHandOver.attempts c s = ∅)
    (work : Nonempty (SituatedMissionTrial.I fits) ∨ (SituatedFitRow.requests c s).Nonempty)
    (lower : ScoreOrder ht s) :
    none ∉ SituatedNextMove.winners c fits s ht h := by
  unfold SituatedNextMove.winners
  by_cases empty : SituatedFitRow.requests c s = ∅
  · rw [SituatedFitRow.noRequests _ _ _ _ _ empty,SituatedNextMove.winnersFor]
    obtain ⟨i⟩ := work.resolve_right (by simp [empty])
    let g := SituatedMissionTrial.allowed c fits s
    let q := SituatedHandOver.forecast c fits s
    have ok : g {i} ∅ := by
      obtain ⟨r,e,_⟩ := h.1 i
      simp [g,SituatedMissionTrial.allowed,LifecycleFirstFit.good]
      exact ⟨r,e⟩
    have strict := comparison ht s g q i (by simp [g,SituatedMissionTrial.allowed,LifecycleFirstFit.good])
      ok (lower g q (fun p y z hp => SituatedHandOver.unchanged c fits s p y z
        (hp.imp id fun a => ⟨noneLeft,a⟩)) (preserves _ _ _ _ _ _ _) i)
    intro mem
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp mem
    cases u with
    | handOver => exact strict hu
    | addJoining j => exact j.elim
    | addSquare _ => contradiction
  · rw [SituatedFitRow.withRequests _ _ _ _ _ empty,SituatedNextMove.winnersFor]
    let rs := SituatedFitRow.requests c s
    let g := SituatedFitRow.allowed c fits s rs
    let q := SituatedFitRow.prediction c fits s rs
    let i : SituatedFitRow.Entry fits rs := .inr ⟨_,(Finset.nonempty_iff_ne_empty.mpr empty).choose_spec⟩
    have ok : g {i} ∅ := by simp [g,SituatedFitRow.allowed,i]
    have strict := comparison ht s g q i (by simp [g,SituatedFitRow.allowed])
      ok (lower g q (by
        intro p y z hp
        rcases hp with a|a
        · simp [q,SituatedFitRow.prediction,SituatedHandOver.predict,a]
        · simp [q,SituatedFitRow.prediction,SituatedHandOver.predict,noneLeft,a,
            SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight]) (preserves _ _ _ _ _ _ _) i)
    intro mem
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp mem
    cases u with
    | handOver => exact strict hu
    | addJoining j => exact j.elim
    | addSquare _ => contradiction

theorem stopOnly (h : SituatedFitRow.InHand c fits s)
    (stop : SituatedNextMove.choose c fits s ht h = .stop)
    (lower : ScoreOrder ht s) :
    fits = [] ∧ SituatedFitRow.requests c s = ∅ := by
  obtain ⟨eq,noneLeft⟩ := SituatedNextMove.returns c fits s ht h stop
  have no : ¬(Nonempty (SituatedMissionTrial.I fits) ∨ (SituatedFitRow.requests c s).Nonempty) :=
    fun w => noHand ht c fits s h noneLeft w lower (by simp [eq])
  constructor
  · cases fits with
    | nil => rfl
    | cons a l => exact (no (.inl ⟨⟨0,by simp⟩⟩)).elim
  · exact Finset.not_nonempty_iff_eq_empty.mp (fun h => no (.inr h))

end
end DarkTower.WarMachine.SituatedNoReturn
