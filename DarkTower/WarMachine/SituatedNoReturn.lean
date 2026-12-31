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

open SituatedTypingChoice (adequacy channelValues sumVerdicts D)
abbrev F (V : Type) := Finset V
abbrev H (A : Type) := Hidden A (Bits A)
abbrev B (A : Type) := Partial A Empty

def reading (p : B A) (z : F V) : SituatedOpenOutcome V A Empty :=
  ((z,p),p.last.map (fun _ => .fits),if p.phase = .justHanded then some .fits else none)

def verdict (p : B A) (d : D) : ℝ :=
  if p.last = none then noneDueMass d else if d = none then 0 else 1/2

variable (q : EndPrediction V A Empty)

theorem emit (p : B A) (z y : F V) (h : H A) (o : O V A Empty) :
    (model x q).A (z,y,p,h) o = if o.1 = reading p z then adequacy p h.2 o.2 else 0 := by
  rcases o with ⟨⟨a,b,c⟩,d⟩
  cases e : p.last <;> cases b <;> cases c <;>
    simp [model,SituatedTypingChoice.extend,SituatedTypingChoice.likelihood,Readers.situatedOpenA,
      Readers.fitA,Readers.reviewA,reader,reading,SituatedBuildState.start,SituatedBuildState.build,
      e,dueMass,noneDueMass,SituatedPlanSeparation.readers] <;> split_ifs <;> simp_all [dueMass,noneDueMass]

theorem row (p : B A) (z y : F V) (h : H A) :
    rowEntropy (model x q) (z,y,p,h) = if p.last = none then 0 else entropy := by
  rw [rowEntropy,Fintype.sum_prod_type]
  simp_rw [emit]
  simp only [ite_mul,zero_mul,Finset.sum_ite_irrel]
  simp
  cases e : p.last with
  | none => simp [adequacy,e,noneDueMass]
  | some i =>
    simp [adequacy,e,dueMass,sumVerdicts,SituatedTypingChoice.entropy,(channelValues _).1,(channelValues _).2]
    split <;> rw [Real.log_inv] <;> ring

theorem average (p : B A) (d : D) :
    (∑ h : H A, adequacy p h.2 d * SituatedMissionTrial.Provisional.hidden h) = verdict p d := by
  let flip : Bits A ≃ Bits A := ⟨fun v j => !(v j), fun v j => !(v j),
    by intro v; funext j; simp, by intro v; funext j; simp⟩
  let f := fun h : H A => adequacy p h.2 d * SituatedMissionTrial.Provisional.hidden h
  change ∑ h, f h = _
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [two_mul]
  conv_lhs => rhs; rw [← Equiv.sum_comp ((Equiv.refl _).prodCongr flip) f]
  rw [← Finset.sum_add_distrib]
  have eq (h : H A) : f h + f (h.1,flip h.2) =
      (verdict p d + verdict p d) * SituatedMissionTrial.Provisional.hidden h := by
    change adequacy p h.2 d * _ + adequacy p (fun j => !(h.2 j)) d * _ = _
    rw [show SituatedMissionTrial.Provisional.hidden (h.1,flip h.2) = SituatedMissionTrial.Provisional.hidden h from rfl,← add_mul]
    cases e : p.last with
    | none => simp [adequacy,e,verdict]
    | some i =>
      cases d <;> simp [adequacy,e,verdict,dueMass]
      rename_i w
      cases w <;> cases h.2 i <;> norm_num [(channelValues _).1,(channelValues _).2]
  change ∑ h : H A, (f h + f (h.1,flip h.2)) = _
  simp_rw [eq]
  rw [← Finset.mul_sum,SituatedMissionTrial.Provisional.total,mul_one,two_mul]

def law (p : B A) (r : F V → ℝ) (z : S V A Empty) :=
  if z.2.2.1 = p then r z.1 * q.mass p z.1 z.2.1 * SituatedMissionTrial.Provisional.hidden z.2.2.2 else 0

def point (x z : F V) : ℝ := if z = x then 1 else 0

theorem advance (σ : ℕ → M (A := A)) (n : ℕ) (p : B A) (r : F V → ℝ)
    (roll : rolloutState (model x q) σ n = law q p r) :
    rolloutState (model x q) σ (n+1) =
      law q (step (σ n) p) (fun y => ∑ z, r z * q.mass p z y) := by
  funext s
  rcases s with ⟨a,b,c,h⟩
  rw [rolloutState_succ,roll]
  simp only [model,situatedBuildKernel,SituatedBuildState.start,SituatedBuildState.finish,
    SituatedBuildState.build,law,Fintype.sum_prod_type (α₁ := F V),Fintype.sum_prod_type (α₁ := B A),ite_mul,mul_ite,mul_zero,zero_mul,
    Prod.mk.injEq,ite_and]
  simp [Finset.sum_ite_irrel,Finset.sum_ite_eq,mul_assoc]
  split
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    ring
  · rfl


theorem projected (σ : ℕ → M (A := A)) (n : ℕ) (p : B A) (r : F V → ℝ)
    (roll : rolloutState (model x q) σ n = law q p r) (o : O V A Empty) :
    predictedOutcome (model x q) σ n o =
      if o.1 = reading p o.1.1.1 then r o.1.1.1 * verdict p o.2 else 0 := by
  unfold predictedOutcome
  rw [roll]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := F V), Fintype.sum_prod_type (α₁ := B A)]
  simp only [law,emit,ite_mul,mul_ite,mul_zero,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have avg (z y : F V) :
      ∑ h : H A, adequacy p h.2 o.2 * (r z * q.mass p z y * SituatedMissionTrial.Provisional.hidden h) =
        r z * q.mass p z y * verdict p o.2 := by
    rw [← average,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [avg]
  simp only [← Finset.sum_mul,← Finset.mul_sum,q.rowsum,mul_one]
  rw [Finset.sum_eq_single o.1.1.1]
  · intro z _ ne
    rw [if_neg (fun e => ne (congrArg (·.1.1) e).symm)]
  · simp

theorem ambiguity (σ : ℕ → M (A := A)) (n : ℕ) (p : B A) (r : F V → ℝ)
    (roll : rolloutState (model x q) σ n = law q p r) :
    stepAmbiguity (model x q) σ n = if p.last = none then 0 else entropy := by
  have eq (z : S V A Empty) : rolloutState (model x q) σ n z * rowEntropy (model x q) z =
      rolloutState (model x q) σ n z * (if p.last = none then 0 else entropy) := by
    rw [roll]
    rcases z with ⟨a,b,c,h⟩
    simp only [law,row]
    split <;> simp_all
  unfold stepAmbiguity
  simp_rw [eq]
  rw [← Finset.sum_mul,rolloutState_sum,one_mul]

def price (w z : F V) (n : ℕ) : ℝ :=
  (canonicalPlan (I := A) (J := Empty) w).mass n ((z,start),none,none) / 3

omit [DecidableEq A] in
theorem pricePos (w z : F V) (n : ℕ) : 0 < price (A := A) w z n :=
  div_pos (canonicalPlan_pos _ _ _) (by norm_num)

omit [DecidableEq A] in
theorem higher (w z : F V) (n : ℕ) (h : x ⊆ z) :
    price (A := A) w x n ≤ price (A := A) w z n := by
  have m : (w ∩ x).card ≤ (w ∩ z).card :=
    Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl h)
  unfold price
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold canonicalPlan normalizePlan
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => (PlanPreference w).nonneg _ _)
  exact pow_le_pow_right₀ (by norm_num [factBase]) m


theorem stepBound (w : F V) (σ : ℕ → M (A := A)) (n : ℕ) (p : B A) (r : F V → ℝ)
    (roll : rolloutState (model x q) σ n = law q p r)
    (support : ∀ z, r z ≠ 0 → x ⊆ z) (bound : ∀ z, r z ≤ 1) :
    let k := Real.log (1 / price (A := A) w x n)
    let term := stepTerm (model x q) σ n (preference w).mass
    term ≤ ↑(if p.last = none then k else k - Real.log 2 + entropy) ∧
      (p.last = none → r = point x → term = ↑k) := by
  let c := price (A := A) w x n
  let d : ℝ := if p.last = none then 1 else 1/2
  have hc : 0 < c := pricePos _ _ _
  have hd : 0 < d := by unfold d; split <;> norm_num
  let f := predictedOutcome (model x q) σ n
  let C := (preference (I := A) (J := Empty) w).mass n
  have pos (o : O V A Empty) : 0 < C o := div_pos (canonicalPlan_pos _ _ _) (by norm_num)
  have no : ¬ ∃ o, 0 < f o ∧ C o = 0 := fun ⟨o,_,e⟩ => (pos o).ne' e
  have rhs : ∑ o, f o * Real.log (d / c) = Real.log (d / c) := by
    rw [← Finset.sum_mul,show ∑ o, f o = 1 from predictedOutcome_sum _ _ _,one_mul]
  have risk : stepRisk (model x q) σ n C ≤ ↑(Real.log (d/c)) := by
    rw [stepRisk,if_neg no,EReal.coe_le_coe_iff,← rhs]
    apply Finset.sum_le_sum
    intro o _
    change (if 0 < f o then f o * Real.log (f o / C o) else 0) ≤ _
    split
    · rename_i h
      have e : f o = r o.1.1.1 * verdict p o.2 := by
        unfold f
        rw [projected x q σ n p r roll]
        split
        · rfl
        · rename_i e; unfold f at h; rw [projected x q σ n p r roll,if_neg e] at h; exact (lt_irrefl _ h).elim
      have lo : c ≤ C o := higher x w _ n (support _ (fun z => by rw [e,z,zero_mul] at h; exact lt_irrefl _ h))
      have hi : f o ≤ d := by
        rw [e]
        refine (mul_le_mul_of_nonneg_right (bound _) ?_).trans ?_
        · unfold verdict; split <;> first | exact noneDueMass_nonneg _ | split <;> norm_num
        · unfold d verdict; cases o.2 <;> split <;> norm_num [noneDueMass]; simp
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos h (pos o))
        (div_le_div₀ hd.le hi hc lo)) h.le
    · rename_i h
      rw [le_antisymm (not_lt.mp h) (predictedOutcome_nonneg _ _ _ _),zero_mul]
  have exactRisk (h : p.last = none) (hr : r = point x) :
      stepRisk (model x q) σ n C = ↑(Real.log (1/c)) := by
    rw [stepRisk,if_neg no,Finset.sum_eq_single (reading p x,none)]
    · rw [projected x q σ n p r roll]
      rw [show C (reading p x,none) = c from rfl]
      simp [reading,verdict,hr,h,point,noneDueMass]
    · rintro ⟨u,v⟩ _ ne
      rw [projected x q σ n p r roll]
      simp [verdict,hr,h,point,noneDueMass]
      grind
    · simp
  dsimp only
  rw [stepTerm,ambiguity x q σ n p r roll]
  constructor
  · apply (add_le_add_left risk _).trans
    unfold d
    split
    · simp [c]
    · rw [← EReal.coe_add,EReal.coe_le_coe_iff]
      change Real.log (1/2 / c) + entropy ≤ Real.log (1/c) - Real.log 2 + entropy
      rw [Real.log_div (by norm_num) hc.ne',Real.log_div one_ne_zero hc.ne',Real.log_div one_ne_zero (by norm_num : (2:ℝ) ≠ 0),Real.log_one]
      linarith
  · intro h hp
    rw [exactRisk h hp,if_pos h]; simp [c]


variable (empty : ∀ p y z, p.phase ≠ .justHanded ∨ p.squares = ∅ →
    q.mass p y z = if z = y then 1 else 0)

include empty in
theorem initialRoll (σ : ℕ → M (A := A)) :
    rolloutState (model x q) σ 0 = law q start (point x) := by
  funext s
  rcases s with ⟨a,b,c,h⟩
  change (if a = x ∧ c = start then SituatedTypingChoice.stay.mass start x b *
    SituatedMissionTrial.Provisional.hidden h else 0) = _
  simp [law,point,SituatedTypingChoice.stay,empty start a b (.inl (by simp [start]))]
  split_ifs <;> simp_all

omit [Fintype A] [DecidableEq A] in
include empty in
theorem stationary (p : B A) (h : p.phase ≠ .justHanded ∨ p.squares = ∅) (r : F V → ℝ) :
    (fun y => ∑ z, r z * q.mass p z y) = r := by
  funext y
  simp [empty p _ _ h]

include empty in
theorem handRoll (σ : ℕ → M (A := A)) (all : ∀ k, σ k = .handOver) (n : ℕ) :
    ∃ p : B A, p.last = none ∧ p.squares = ∅ ∧ rolloutState (model x q) σ n = law q p (point x) := by
  induction n with
  | zero => exact ⟨start,rfl,rfl,initialRoll x q empty σ⟩
  | succ n ih =>
    obtain ⟨p,_,sq,roll⟩ := ih
    rw [advance x q σ n p _ roll,stationary q empty p (.inr sq),all]
    exact ⟨_,by cases hp : p.phase <;> simp [step,hp],by cases hp : p.phase <;> simp [step,hp,sq],rfl⟩

include empty in
theorem addRoll (σ : ℕ → M (A := A)) (i : A) (first : σ 0 = .addSquare i)
    (rest : ∀ k, σ (k+1) = .handOver) (n : ℕ) :
    ∃ p : B A, p.last = (if n = 0 then some i else none) ∧
      (n = 0 → p = step (.addSquare i) start) ∧
      (n = 1 → p = step .handOver (step (.addSquare i) start)) ∧
      (2 ≤ n → p.phase = .done) ∧
      rolloutState (model x q) σ (n+1) = law q p
        (if n ≤ 1 then point x else q.mass (step .handOver (step (.addSquare i) start)) x) := by
  induction n with
  | zero =>
    rw [advance x q σ 0 start _ (initialRoll x q empty σ),stationary q empty start (.inr rfl),first]
    exact ⟨_,rfl,fun _ => rfl,by simp,by simp,rfl⟩
  | succ n ih =>
    obtain ⟨p,_,firstP,secondP,done,roll⟩ := ih
    rw [advance x q σ _ p _ roll,rest]
    cases n with
    | zero =>
      rw [firstP rfl]
      rw [stationary q empty _ (.inl (by simp [step,start]))]
      exact ⟨_,rfl,by simp,fun _ => rfl,by simp,rfl⟩
    | succ k =>
      have hp : p.phase ≠ .building := by
        cases k with
        | zero => rw [secondP rfl]; simp [step,start]
        | succ k => rw [done (by omega)]; simp
      rw [step_of_not_building hp]
      refine ⟨⟨p.squares,p.joinings,.done,none⟩,rfl,by simp,by omega,fun _ => rfl,?_⟩
      cases k with
      | zero => rw [secondP rfl]; simp [point]
      | succ k =>
        rw [stationary q empty p (.inl (by rw [done (by omega)]; simp))]
        simp


theorem gain : entropy < Real.log 2 := by
  let f := SituatedTypingChoice.settled
  have nn : ∀ a, 0 ≤ f a := by intro a; unfold f SituatedTypingChoice.settled; split <;> norm_num
  have total : ∑ a, f a = 1 := by simp [f,SituatedTypingChoice.settled]
  have lt := SituatedTypingChoice.strict f nn total LifecycleFirstFit.Example.i0
  rw [(SituatedTypingChoice.scores f nn total LifecycleFirstFit.Example.i0).1,(SituatedTypingChoice.scores f nn total LifecycleFirstFit.Example.i0).2,
    EReal.coe_lt_coe_iff,Real.log_div (by norm_num) (by norm_num)] at lt
  linarith

include ht empty in
theorem score (w : F V) (i : A) (pos : ∀ p y z, 0 < q.mass p y z → y ⊆ z) :
    let a := policySeq (Nat.lt_of_lt_of_le (by decide : 0 < 2) ht) (add i)
    let b := policySeq (Nat.lt_of_lt_of_le (by decide : 0 < 2) ht) (hand (A := A))
    ∑ j : Fin T, stepTerm (model x q) a (j.val+1) (preference w).mass <
      ∑ j : Fin T, stepTerm (model x q) b (j.val+1) (preference w).mass := by
  intro a b
  let f := fun j : Fin T => stepTerm (model x q) a (j.val+1) (preference w).mass
  let g := fun j : Fin T => stepTerm (model x q) b (j.val+1) (preference w).mass
  have bound (j : Fin T) : f j ≤ g j ∧ (j.val = 0 → f j < g j) := by
    obtain ⟨p,h,_,roll⟩ := handRoll x q empty b (by intro k; simp [b,policySeq,hand]) (j.val+1)
    have h1 := (stepBound x q w b _ _ _ roll
      (by intro z hz; simp [point] at hz; exact hz ▸ Finset.Subset.rfl)
      (by intro z; unfold point; split <;> norm_num)).2 h rfl
    obtain ⟨v,last,_,_,_,roll'⟩ := addRoll x q empty a i (by simp [a,policySeq,add,show 0 < T by omega])
      (by intro k; simp [a,policySeq,add,show T - 1 ≠ 0 by omega]) j.val
    have h2 := (stepBound x q w a _ _ _ roll' (by
      intro z hz
      split at hz
      · simp [point] at hz; exact hz ▸ Finset.Subset.rfl
      · exact pos _ _ _ (lt_of_le_of_ne (q.nonneg _ _ _) (Ne.symm hz))) (by
      intro z
      split
      · unfold point; split <;> norm_num
      · exact (Finset.single_le_sum (fun y _ => q.nonneg _ _ y) (Finset.mem_univ z)).trans_eq (q.rowsum _ _))).1
    unfold f g
    rw [h1]
    by_cases zero : j.val = 0
    · simp only [last,zero,if_true,reduceCtorEq,if_false] at h2
      have strict : stepTerm (model x q) a (j.val+1) (preference w).mass <
          ↑(Real.log (1 / price (A := A) w x (j.val+1))) := by
        rw [zero]
        apply lt_of_le_of_lt h2
        rw [EReal.coe_lt_coe_iff]
        linarith [gain]
      exact ⟨strict.le,fun _ => strict⟩
    · simp only [last,zero,if_false] at h2
      exact ⟨h2,fun e => (zero e).elim⟩
  let j : Fin T := ⟨0,by omega⟩
  have h := (bound j).2 rfl
  have rest := Finset.sum_le_sum (s := Finset.univ.erase j) (fun k _ => (bound k).1)
  have noBot : ∑ k ∈ Finset.univ.erase j, g k ≠ ⊥ := by
    apply ne_of_gt
    apply lt_of_lt_of_le (show (⊥ : EReal) < 0 by simp)
    exact Finset.sum_nonneg fun k _ => stepTerm_nonneg _ _ _ _ ((preference w).nonneg _)
      (SituatedTypingChoice.preferenceSum w _)
  have finite (k : Fin T) : g k = ↑(Real.log (1 / price (A := A) w x (k.val+1))) := by
    obtain ⟨p,h,_,roll⟩ := handRoll x q empty b (by intro m; simp [b,policySeq,hand]) (k.val+1)
    exact (stepBound x q w b _ _ _ roll
      (by intro z hz; simp [point] at hz; exact hz ▸ Finset.Subset.rfl)
      (by intro z; unfold point; split <;> norm_num)).2 h rfl
  have noTop : ∑ k ∈ Finset.univ.erase j, g k ≠ ⊤ := by
    simp_rw [finite]
    suffices ∀ u : Finset (Fin T), (∑ k ∈ u, (Real.log (1 / price (A := A) w x (k.val+1)) : EReal)) ≠ ⊤ from this _
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert k u hk ih =>
      rw [Finset.sum_insert hk]
      rw [add_comm]
      exact (EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mpr ih
  have e := EReal.add_lt_add_of_lt_of_le' h rest noBot (fun hz _ => (noTop hz).elim)
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ j),Finset.add_sum_erase _ _ (Finset.mem_univ j)] at e
  exact e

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

theorem ScoreOrder :
  ∀ {B : Type} [Fintype B] [DecidableEq B] (g : Finset B → Finset Empty → Prop)
      (q : EndPrediction V B Empty), (∀ p y z, p.phase ≠ .justHanded ∨ p.squares = ∅ →
        q.mass p y z = if z = y then 1 else 0) →
      (∀ p y z, 0 < q.mass p y z → y ⊆ z) →
      ∀ i : B, G (SituatedFitRow.buildTrial s q g ht) (LifecycleClick.finish s) (add i) <
        G (SituatedFitRow.buildTrial s q g ht) (LifecycleClick.finish s) hand := by
  intro B _ _ g Q empty pos i
  rw [evaluated _ _ Q rfl rfl,evaluated _ _ Q rfl rfl]
  exact score ht (LifecycleClick.finish s) Q empty (SituatedMissionTrial.wanted s) i pos

theorem expandedNoHand (h : SituatedFitRow.InHand c fits s)
    (noneLeft : SituatedHandOver.attempts c s = ∅)
    (work : Nonempty (SituatedMissionTrial.I fits) ∨ (SituatedFitRow.requests c s).Nonempty)
    (more : SituatedNextMove.extra c s ≠ []) :
    none ∉ SituatedNextMove.winners c fits s ht h := by
  let rs := SituatedFitRow.requests c s
  let ps := (SituatedNextMove.extra c s).toFinset
  let g := SituatedSplitRow.allowed c s fits rs ps
  let q := SituatedSplitRow.prediction c s fits rs ps
  have candidate : ∃ i, g {i} ∅ := by
    rcases work with ⟨⟨i⟩⟩|⟨i,hi⟩
    · obtain ⟨r,e,_⟩ := h.1 i
      refine ⟨.inl (.inl i),?_⟩
      simp [g,SituatedSplitRow.allowed]
      exact ⟨r,e⟩
    · refine ⟨.inl (.inr ⟨i,hi⟩),?_⟩
      simp [g,SituatedSplitRow.allowed]
  obtain ⟨i,one⟩ := candidate
  have idle (d : Partial (SituatedSplitRow.Entry fits rs ps) Empty) (y z : Finset V)
      (hp : d.phase ≠ .justHanded ∨ d.squares = ∅) : q.mass d y z = if z = y then 1 else 0 := by
    rcases hp with a|a
    · simp [q,SituatedSplitRow.prediction,SituatedSplitRow.ordinary,SituatedHandOver.predict,
        SituatedSplitRow.project,a]
    · simp [q,SituatedSplitRow.prediction,SituatedSplitRow.ordinary,SituatedHandOver.predict,
        SituatedSplitRow.project,SituatedSplitRow.active,SituatedSplitRow.remaining,noneLeft,a,
        SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight]
  have pos (d : Partial (SituatedSplitRow.Entry fits rs ps) Empty) (y z : Finset V)
      (hp : 0 < q.mass d y z) : y ⊆ z := by
    simp only [q,SituatedSplitRow.prediction] at hp
    split at hp
    · exact preserves _ _ _ _ _ _ _ _ _ _ hp
    · by_contra bad
      apply lt_irrefl (0:ℝ)
      apply hp.trans_le
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro gains _
      have zero : (SituatedSplitRow.ordinary s fits rs (SituatedSplitRow.remaining c s fits rs ps d)).mass
          (SituatedSplitRow.project fits rs ps d) (y ∪ Finset.univ.biUnion gains) z = 0 := by
        apply le_antisymm _ (EndPrediction.nonneg _ _ _ _)
        apply le_of_not_gt
        intro hit
        exact bad (Finset.subset_union_left.trans (preserves _ _ _ _ _ _ _ _ _ _ hit))
      rw [zero,mul_zero]
  have strict := comparison ht s g q i (by simp [g,SituatedSplitRow.allowed]) one
    (ScoreOrder ht s g q idle pos i)
  rw [SituatedNextMove.winners,if_neg more]
  intro mem
  obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp mem
  cases u with
  | handOver => exact strict hu
  | addJoining j => exact j.elim
  | addSquare _ => cases eq

set_option maxHeartbeats 1000000 in
theorem noHand (h : SituatedFitRow.InHand c fits s)
    (noneLeft : SituatedHandOver.attempts c s = ∅)
    (work : Nonempty (SituatedMissionTrial.I fits) ∨ (SituatedFitRow.requests c s).Nonempty) :
    none ∉ SituatedNextMove.winners c fits s ht h := by
  by_cases plain : SituatedNextMove.extra c s = []
  case neg => exact expandedNoHand ht c fits s h noneLeft work plain
  rw [SituatedNextMove.ordinaryTrial c fits s ht h plain]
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
      ok (ScoreOrder ht s g q (fun p y z hp => SituatedHandOver.unchanged c fits s p y z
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
      ok (ScoreOrder ht s g q (by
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
    (stop : SituatedNextMove.choose c fits s ht h = .stop) :
    fits = [] ∧ SituatedFitRow.requests c s = ∅ := by
  obtain ⟨eq,noneLeft⟩ := SituatedNextMove.returns c fits s ht h stop
  have no : ¬(Nonempty (SituatedMissionTrial.I fits) ∨ (SituatedFitRow.requests c s).Nonempty) :=
    fun w => noHand ht c fits s h noneLeft w (by simp [eq])
  constructor
  · cases fits with
    | nil => rfl
    | cons a l => exact (no (.inl ⟨⟨0,by simp⟩⟩)).elim
  · exact Finset.not_nonempty_iff_eq_empty.mp (fun h => no (.inr h))

end
end DarkTower.WarMachine.SituatedNoReturn
