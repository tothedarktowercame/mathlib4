import DarkTower.WarMachine.SituatedNoReturn

/-! # The first decision with one adequacy bit

Complete SituatedFitRow.buildTrial using SituatedNoReturn.model and emit.
The start, finish, partial build, outcomes, preference, habit and temperature
are the same. Redraw one bit at the provisional adequacy prior on every move.
When no verdict is due the false value encodes the single empty reading.
The comparison is for the first decision from the initial reading only.
After an adequate reading, adding the same square again predicts adequacy
with probability 41/50 in the full model and 1/2 here. The click plans
afresh, so it only uses turn zero.
-/
namespace DarkTower.WarMachine.SituatedSmallState
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyHorizon PolicyRollout
open SituatedNoReturn (F H B M P model seen reading emit)
open SituatedTypingChoice (S O Bits adequacy channelValues)
open SituatedMissionTrial.Provisional (hidden)
open LifecycleFirstStep.Defaults (provisional)
open scoped Classical
noncomputable section

local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro v; cases v <;> rfl, by intro b; cases b <;> rfl⟩

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  (x : F V) (q : EndPrediction V A Empty)
abbrev Small (V A : Type) := F V × F V × B A × Bool
abbrev Out (V A : Type) := O V A Empty

def bit (b : Bool) : ℝ := if b then provisional.adequacy else 1 - (provisional.adequacy : ℝ)
theorem fair (b : Bool) : bit b = 1/2 := by cases b <;> norm_num [bit,provisional]
def draw (p : B A) (b : Bool) : ℝ :=
  if p.last = none then (if b then 0 else 1) else bit b
omit [Fintype A] [DecidableEq A] in
theorem total (p : B A) : draw p true + draw p false = 1 := by simp [draw,fair]; split <;> norm_num
omit [Fintype A] [DecidableEq A] in
theorem nonneg (p : B A) (b : Bool) : 0 ≤ draw p b := by
  simp only [draw,fair]; split_ifs <;> norm_num

def lift (s : Small V A) : S V A Empty :=
  (s.1,s.2.1,s.2.2.1,(fun _ => false, fun _ => s.2.2.2))

def withDraw (d : B A → Bool → ℝ) (nn : ∀ p b, 0 ≤ d p b) (sum : ∀ p, d p true + d p false = 1) :
    ForwardModel (Small V A) (Out V A) (M (A := A)) where
  A s := (model x q).A (lift s)
  A_nonneg s := (model x q).A_nonneg (lift s)
  A_colsum s := (model x q).A_colsum (lift s)
  q₀ s := if s.1 = x ∧ s.2.1 = x ∧ s.2.2.1 = start then d s.2.2.1 s.2.2.2 else 0
  q₀_nonneg s := by split; exact nn _ _; exact le_rfl
  q₀_sum := by simp [Fintype.sum_prod_type,ite_and,Finset.sum_ite_irrel,sum]
  B u s t := if t.1 = s.2.1 ∧ t.2.2.1 = step u s.2.2.1 then
    q.mass t.2.2.1 t.1 t.2.1 * d t.2.2.1 t.2.2.2 else 0
  B_nonneg u s t := by
    split
    · exact mul_nonneg (q.nonneg _ _ _) (nn _ _)
    · exact le_rfl
  B_rowsum u s := by
    simp [Fintype.sum_prod_type,ite_and,Finset.sum_ite_irrel,← Finset.mul_sum,sum,q.rowsum]

def small := withDraw x q draw nonneg total

/-- The fair marginal at a single entry, tested against an arbitrary function. -/
theorem marginal (p : B A) (g : Bits A → ℝ) (dep : ∀ a b, (∀ i, p.last = some i → a i = b i) → g a = g b) :
    ∑ h : H A, g h.2 * hidden h = ∑ b, g (fun _ => b) * draw p b := by
  by_cases none : p.last = none
  · simp_rw [fun h : H A => dep h.2 (fun _ => false) (by simp [none])]
    simp [draw,none,← Finset.mul_sum,SituatedMissionTrial.Provisional.total]
  let flip : Bits A ≃ Bits A := ⟨fun v j => !(v j), fun v j => !(v j),
    by intro v; funext j; simp, by intro v; funext j; simp⟩
  let f := fun h : H A => g h.2 * hidden h
  change ∑ h, f h = _
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [two_mul]
  conv_lhs => rhs; rw [← Equiv.sum_comp ((Equiv.refl _).prodCongr flip) f]
  rw [← Finset.sum_add_distrib]
  have eq (h : H A) : f h + f (h.1,flip h.2) =
      (g (fun _ => false) + g (fun _ => true)) * hidden h := by
    change g h.2 * _ + g (fun j => !(h.2 j)) * hidden h = _
    rw [← add_mul]
    cases e : p.last with
    | none => rw [dep h.2 (fun _ => false) (by simp [e]),dep (fun j => !(h.2 j)) (fun _ => true) (by simp [e])]
    | some i =>
      cases b : h.2 i
      · rw [dep h.2 (fun _ => false) (by simp [e,b]),dep (fun j => !(h.2 j)) (fun _ => true) (by simp [e,b])]
      · rw [dep h.2 (fun _ => true) (by simp [e,b]),dep (fun j => !(h.2 j)) (fun _ => false) (by simp [e,b]),add_comm]
  change ∑ h : H A, (f h + f (h.1,flip h.2)) = _
  simp_rw [eq]
  rw [← Finset.mul_sum,SituatedMissionTrial.Provisional.total]
  simp [draw,none,fair]
  ring

def visible (σ : ℕ → M (A := A)) : ℕ → F V → F V → B A → ℝ
  | 0, z, y, p => if z = x ∧ y = x ∧ p = start then 1 else 0
  | n+1, z, y, p => ∑ a, ∑ r, if p = step (σ n) r then
      q.mass p z y * visible σ n a z r else 0

variable (σ : ℕ → M (A := A))

theorem fullRoll (n : ℕ) (z y : F V) (p : B A) (h : H A) :
    rolloutState (model x q) σ n (z,y,p,h) = visible x q σ n z y p * hidden h := by
  induction n generalizing z y p with
  | zero =>
    change (if z = x ∧ p = start then SituatedTypingChoice.stay.mass start x y * hidden h else 0) = _
    simp [visible,SituatedTypingChoice.stay,ite_and]
    split_ifs <;> simp_all
  | succ n ih =>
    rw [rolloutState_succ,visible]
    simp only [model,situatedBuildKernel,SituatedBuildState.start,SituatedBuildState.finish,
      SituatedBuildState.build,Fintype.sum_prod_type (α₁ := F V),Fintype.sum_prod_type (α₁ := B A),
      Prod.mk.injEq,ite_and,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,Finset.sum_const_zero,Finset.sum_mul]
    simp only [mul_assoc]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
    split
    · rename_i h
      rw [h]
      exact congrArg (fun v => q.mass (step (σ n) r) z y * v) (ih a z r)
    · rfl

theorem smallRoll (n : ℕ) (z y : F V) (p : B A) (b : Bool) :
    rolloutState (small x q) σ n (z,y,p,b) = visible x q σ n z y p * draw p b := by
  induction n generalizing z y p b with
  | zero => simp [rolloutState_zero,small,withDraw,visible]
  | succ n ih =>
    rw [rolloutState_succ,visible]
    simp only [ih]
    simp only [small,withDraw,Fintype.sum_prod_type (α₁ := F V),Fintype.sum_prod_type (α₁ := B A),
      ite_and,ite_mul,zero_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq,Finset.mem_univ,
      if_true,Finset.sum_const_zero,Finset.sum_mul,← Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
    split
    · simp [total,mul_left_comm,mul_comm]
    · rfl

/-- Equality of the pushforward on likelihood rows, including zero-weight policies. -/
theorem rows (n : ℕ) (g : (Out V A → ℝ) → ℝ) :
    ∑ s, g ((model x q).A s) * rolloutState (model x q) σ n s =
      ∑ s, g ((small x q).A s) * rolloutState (small x q) σ n s := by
  simp only [Fintype.sum_prod_type (α₁ := F V),Fintype.sum_prod_type (α₁ := B A),
    fullRoll,smallRoll]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun p _ => ?_
  let f := fun a : Bits A => g ((model x q).A (z,y,p,(fun _ => false,a))) *
    visible x q σ n z y p
  have dep (a b : Bits A) (eq : ∀ i, p.last = some i → a i = b i) : f a = f b := by
    unfold f
    congr 2
    funext o
    rw [emit,emit]
    cases e : p.last <;> simp [adequacy,e,eq]
  simp only [small,withDraw,lift,← mul_assoc]
  rw [← marginal p f dep]
  refine Finset.sum_congr rfl fun h _ => ?_
  dsimp [f]
  congr 3

theorem rowMass (n : ℕ) (a : Out V A → ℝ) :
    ∑ s, (if (model x q).A s = a then rolloutState (model x q) σ n s else 0) =
      ∑ s, (if (small x q).A s = a then rolloutState (small x q) σ n s else 0) := by
  simpa [ite_mul] using rows x q σ n (fun b => if b = a then 1 else 0)

theorem outcomes (n : ℕ) :
    predictedOutcome (model x q) σ n = predictedOutcome (small x q) σ n := by
  funext o
  exact rows x q σ n (fun a => a o)

theorem ambiguity (n : ℕ) :
    stepAmbiguity (model x q) σ n = stepAmbiguity (small x q) σ n := by
  simpa only [stepAmbiguity,rowEntropy,mul_comm] using
    rows x q σ n (fun a => -∑ o, a o * Real.log (a o))

theorem risk (n : ℕ) (C : Out V A → ℝ) :
    stepRisk (model x q) σ n C = stepRisk (small x q) σ n C := by
  rw [stepRisk,stepRisk,outcomes]

variable {T : ℕ}
abbrev Full (V A : Type) [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (T : ℕ) :=
  SituatedFitRow.ModelTrial V A T
def reduced (t : Full V A T) : Trial (Small V A) (Out V A) (M (A := A)) T where
  gen := ⟨small x q,t.gen.C,t.gen.E⟩
  betaPrior := t.betaPrior
  horizon_pos := t.horizon_pos

theorem initial {X : Type} [Fintype X] [DecidableEq X]
    (t : Trial X (Out V A) (M (A := A)) T) (p : P (T := T))
    (law : ∀ z, t.gen.model.A z (seen x 0) * t.gen.model.q₀ z = t.gen.model.q₀ z)
    (zero : t.novelty = fun _ _ => 0) :
    t.freeEnergy (seen x) p 0 = 0 ∧ t.expectedFreeEnergy (seen x) p 0 =
      horizonEFE t.gen.model t.horizon_pos p (t.gen.C.shift 0).mass := by
  have prob : ExactBeliefTrajectory.observationProbability t.gen.model.A noTransition
      (seen x 0) t.gen.model.q₀ = 1 := by
    rw [ExactBeliefTrajectory.observationProbability,predictedState_noTransition]
    simp_rw [law]
    exact t.gen.model.q₀_sum
  have h : t.beliefUnder (seen x) p 0 = some (initialBeliefAsBelief t.gen.model) := by
    rw [Trial.beliefUnder]
    cases e : bayesUpdate t.gen.model noTransition noTransition_nonneg (seen x 0)
        (initialBeliefAsBelief t.gen.model) with
    | none => exact (one_ne_zero (prob.symm.trans ((bayesUpdate_eq_none_iff _ _ _ _ _).mp e))).elim
    | some b =>
      apply congrArg some
      have hh := bayesUpdate_eq_some _ _ _ _ _ _ e
      change ExactBeliefTrajectory.exactUpdate _ _ _ _ = _ at hh
      unfold ExactBeliefTrajectory.exactUpdate at hh
      simp only [initialBeliefAsBelief,prob,one_ne_zero,if_false,div_one,predictedState_noTransition,
        Option.some.injEq] at hh
      have eq : b.p = t.gen.model.q₀ := hh.symm.trans (funext law)
      cases b
      simp only [initialBeliefAsBelief] at eq ⊢
      congr
  constructor
  · rw [Trial.freeEnergy,Trial.stepFreeEnergy_zero _ _ _ h,prob]; simp
  rw [Trial.expectedFreeEnergy,h]
  simp only [dif_pos t.horizon_pos,planningModel_initial,Trial.noveltyFrom,Trial.noveltyStep,zero,
    mul_zero,Finset.sum_const_zero,EReal.coe_zero,sub_zero,DarkTower.AIF.expectedFreeEnergy]
  have eq : restOfPolicy p 0 = p := by
    funext j
    exact congrArg p (Fin.ext (Nat.zero_add _))
  rw [eq]

theorem smallLaw (z : Small V A) :
    (small x q).A z (seen x 0) * (small x q).q₀ z = (small x q).q₀ z := by
  rcases z with ⟨a,b,p,d⟩
  simp only [small,withDraw,lift]
  split
  · rename_i h
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [emit,reading,seen,adequacy,start,noneDueMass]
  · simp

variable (t : Full V A T)
structure Agreement : Prop where
  energy : ∀ π, t.freeEnergy (seen x) π 0 = 0 ∧ (reduced x q t).freeEnergy (seen x) π 0 = 0
  score : (fun π => t.expectedFreeEnergy (seen x) π 0) = fun π => (reduced x q t).expectedFreeEnergy (seen x) π 0
  posterior : t.policyPosterior (seen x) t.betaPrior 0 =
    (reduced x q t).policyPosterior (seen x) t.betaPrior 0
  mass : t.actionMass (seen x) t.betaPrior 0 t.horizon_pos =
    (reduced x q t).actionMass (seen x) t.betaPrior 0 t.horizon_pos

theorem agrees (hm : t.gen.model = model x q) (zero : t.novelty = fun _ _ => 0) :
    Agreement x q t := by
  have law (z) : t.gen.model.A z (seen x 0) * t.gen.model.q₀ z = t.gen.model.q₀ z := by
    rw [hm]; exact SituatedNoReturn.firstLaw x q z
  have a := fun π => initial x t π law zero
  have b := fun π => initial x (reduced x q t) π (smallLaw x q) rfl
  have e : ∀ π, t.freeEnergy (seen x) π 0 = 0 ∧ (reduced x q t).freeEnergy (seen x) π 0 = 0 :=
    fun π => ⟨(a π).1,(b π).1⟩
  have g : (fun π => t.expectedFreeEnergy (seen x) π 0) =
      fun π => (reduced x q t).expectedFreeEnergy (seen x) π 0 := by
    funext π
    rw [(a π).2,(b π).2,hm]
    change horizonEFE (model x q) _ π _ = horizonEFE (small x q) t.horizon_pos π (t.gen.C.shift 0).mass
    simp only [horizonEFE,stepTerm,risk,ambiguity]
  have post : t.policyPosterior (seen x) t.betaPrior 0 =
      (reduced x q t).policyPosterior (seen x) t.betaPrior 0 := by
    unfold Trial.policyPosterior
    rw [g,show (fun π => t.freeEnergy (seen x) π 0) =
      (fun π => (reduced x q t).freeEnergy (seen x) π 0) from funext fun π => (e π).1.trans (e π).2.symm]
    rfl
  exact ⟨e,g,post,by funext u; unfold Trial.actionMass; rw [post]⟩

theorem minimum (h : Agreement x q t) :
    (⨅ π, t.expectedFreeEnergy (seen x) π 0) =
      ⨅ π, (reduced x q t).expectedFreeEnergy (seen x) π 0 := congrArg iInf h.score

open LifecycleClick (ViewOn SavedOn finish)
open SituatedFitRow (InHand requests)
variable (s : SavedOn V) (ht : 2 ≤ T) (good : Finset A → Finset Empty → Prop)

theorem build : Agreement (finish s) q (SituatedFitRow.buildTrial s q good ht) :=
  agrees _ _ _ rfl rfl

variable (c : ViewOn V) (fits : LifecycleFirstFit.Catalogue V)
theorem mission (Q : EndPrediction V (SituatedMissionTrial.I fits) Empty) :
    Agreement (finish s) Q (SituatedMissionTrial.trial c fits s Q ht) :=
  agrees _ _ _ rfl rfl

theorem trialCases (hand : InHand c fits s) :
    Sum.elim (Agreement (finish s) (SituatedHandOver.forecast c fits s))
      (Agreement (finish s) (SituatedFitRow.prediction c fits s (requests c s)))
      (SituatedFitRow.trial c fits s ht hand) := by
  by_cases h : requests c s = ∅
  · rw [SituatedFitRow.noRequests _ _ _ _ _ h]
    exact mission s ht c fits _
  · rw [SituatedFitRow.withRequests _ _ _ _ _ h]
    exact build _ _ _ _

def tied (u : Trial (Small V A) (Out V A) (M (A := A)) T) :=
  Finset.univ.filter (u.Selects (seen (finish s)) u.betaPrior 0 u.horizon_pos)

theorem sameTies (h : Agreement (finish s) q t) :
    tied s (reduced (finish s) q t) = SituatedNextMove.tied s ht t := by
  ext u
  simp only [tied,SituatedNextMove.tied,Finset.mem_filter,Trial.Selects]
  change (_ ∧ ∀ v, (reduced (finish s) q t).actionMass _ t.betaPrior 0 t.horizon_pos v ≤
    (reduced (finish s) q t).actionMass _ t.betaPrior 0 t.horizon_pos u) ↔ _
  rw [← h.mass]
  rfl

def winners :=
  let rs := requests c s
  if SituatedNextMove.extra c s ≠ [] then
    (tied s (reduced (finish s) (SituatedSplitRow.prediction c s fits rs (SituatedNextMove.extra c s).toFinset)
      (SituatedFitRow.buildTrial s (SituatedSplitRow.prediction c s fits rs (SituatedNextMove.extra c s).toFinset)
      (SituatedSplitRow.allowed c s fits rs (SituatedNextMove.extra c s).toFinset) ht))).image
      (SituatedNextMove.translate (SituatedNextMove.extendedAction fits rs (SituatedNextMove.extra c s).toFinset))
  else if rs = ∅ then
    (tied s (reduced (finish s) (SituatedHandOver.forecast c fits s)
      (SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht))).image
        (SituatedNextMove.translate (SituatedNextMove.typing fits))
  else
    (tied s (reduced (finish s) (SituatedFitRow.prediction c fits s rs)
      (SituatedFitRow.expanded c fits s rs ht))).image
        (SituatedNextMove.translate (Sum.elim (SituatedNextMove.typing fits) (fun i => .fitRow i.val)))

theorem sameWinners (hand : InHand c fits s) :
    winners s ht c fits = SituatedNextMove.winners c fits s ht hand := by
  unfold winners SituatedNextMove.winners
  dsimp only
  by_cases plain : SituatedNextMove.extra c s = []
  case neg =>
    rw [if_pos (show SituatedNextMove.extra c s ≠ [] from plain),if_neg plain]
    rw [sameTies _ _ _ _ (build _ _ _ _)]
    rfl
  rw [if_neg (not_not.mpr plain),if_pos plain]
  unfold SituatedNextMove.ordinaryWinners
  split
  · rename_i h
    rw [SituatedFitRow.noRequests _ _ _ _ _ h, sameTies _ _ _ _ (mission s ht c fits _)]
    rfl
  · rename_i h
    rw [SituatedFitRow.withRequests _ _ _ _ _ h, SituatedFitRow.expanded, sameTies _ _ _ _ (build _ _ _ _)]
    rfl

def choose :=
  if LifecycleClick.delivered s then LifecycleClick.Action.done else
    (SituatedNextMove.first (SituatedNextMove.ordered c s)
      ((winners s ht c fits).biUnion fun u => match u with | none => ∅ | some a => {a})).getD
      (SituatedNextMove.handOver c s)

theorem sameChoice (hand : InHand c fits s) :
    choose s ht c fits = SituatedNextMove.choose c fits s ht hand := by
  rw [choose,sameWinners _ _ _ _ hand]
  rfl

/-- The adequacy likelihood of the repeated square after a positive reading,
and the two predictions from an independent fresh draw. -/
theorem later : (9:ℝ)/10 * (1/2) / SituatedTypingChoice.Forecast.adequate (1/2) = 9/10 ∧
    SituatedTypingChoice.Forecast.adequate (9/10) = 41/50 ∧
    SituatedTypingChoice.Forecast.adequate provisional.adequacy = 1/2 := by
  norm_num [SituatedTypingChoice.Forecast.adequateValue,provisional]

theorem repeated (i : A) :
    (∑ h : H A, SituatedTypingChoice.channel (h.2 i) .adequate ^ 2 * hidden h) /
      (∑ h : H A, SituatedTypingChoice.channel (h.2 i) .adequate * hidden h) = 41/50 := by
  let p : B A := step (.addSquare i) start
  have dep (g : Bool → ℝ) : ∀ a b : Bits A, (∀ j, p.last = some j → a j = b j) →
      g (a i) = g (b i) := fun _ _ h => congrArg g (h i rfl)
  rw [marginal p _ (dep (fun b => SituatedTypingChoice.channel b .adequate ^ 2)),
      marginal p _ (dep (fun b => SituatedTypingChoice.channel b .adequate))]
  simp [p,step,start,draw,fair,(channelValues _).1]
  norm_num

def wrong := withDraw x q
  (fun p b => if p.last = none then draw p b else if b then 9/10 else 1/10)
  (by intro p b; split; exact nonneg _ _; split <;> norm_num)
  (by intro p; split; exact total _; norm_num)

theorem wrongDraw : SituatedTypingChoice.Forecast.adequate (9/10) ≠
    SituatedTypingChoice.Forecast.adequate provisional.adequacy := by
  rw [later.2.1,later.2.2]; norm_num

theorem firstReading (i : A) (d : B A → Bool → ℝ) (nn : ∀ p b, 0 ≤ d p b)
    (sum : ∀ p, d p true + d p false = 1) (seed : d start false = 1) :
    let p : B A := step (.addSquare i) start
    predictedOutcome (withDraw x q d nn sum) (fun _ => .addSquare i) 1
      (reading p x,some .adequate) = SituatedTypingChoice.Forecast.adequate (d p true) := by
  intro p
  have empty : d start true = 0 := by linarith [sum start]
  have first (z y : F V) (r : B A) (b : Bool) :
      rolloutState (withDraw x q d nn sum) (fun _ => .addSquare i) 1 (z,y,r,b) =
        if z = x ∧ r = p then q.mass p x y * d p b else 0 := by
    simp [rolloutState_succ,rolloutState_zero,withDraw,Fintype.sum_prod_type,ite_and,
      Finset.sum_ite_irrel,p,seed,empty]
    split_ifs <;> simp_all
  simp only [predictedOutcome,Fintype.sum_prod_type (α₁ := F V),Fintype.sum_prod_type (α₁ := B A),
    first]
  simp only [withDraw,lift,emit,ite_and,mul_ite,mul_zero,Finset.sum_ite_irrel]
  simp [p,step,start,adequacy,dueMass,
    SituatedTypingChoice.Forecast.adequate]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,q.rowsum,one_mul]
  have e := sum p
  simp [p,step,start] at e
  linear_combination SituatedTypingChoice.channel false .adequate * e

theorem differs (i : A) :
    predictedOutcome (wrong x q) (fun _ => .addSquare i) 1 ≠
    predictedOutcome (model x q) (fun _ => .addSquare i) 1 := by
  intro eq
  rw [outcomes] at eq
  have h := congrFun eq (reading (step (.addSquare i) start) x,some .adequate)
  unfold wrong small at h
  rw [firstReading _ _ i _ _ _ (by simp [start,draw]),firstReading _ _ i _ _ _ (by simp [start,draw])] at h
  exact wrongDraw h

namespace Example
open LifecycleFirstFit.Example (text pattern alt)
abbrev I := Fin 2
abbrev Facts := Finset (Fin 3)
def cat : LifecycleFirstFit.Catalogue (Fin 3) := [(pattern,.fits),(alt,.fits)]
def forecast : EndPrediction (Fin 3) I Empty :=
  SituatedHandOver.predict ∅ (fun _ => ∅) (fun _ => 0) (fun _ => {2})
    (fun _ => SituatedHandOver.added) (by intro; norm_num)
    (by intro; rw [SituatedHandOver.added,SituatedTypingChoice.Forecast.fresh]; norm_num)
def saved : SavedOn (Fin 3) :=
  ⟨{LifecycleFirstFit.Example.mission with wantOf := fun _ => {0}}, [], [], none⟩
def original : Full (Fin 3) I 3 where
  gen := ⟨model (finish saved) forecast,SituatedTypingChoice.preference {0},
    buildHabit (LifecycleFirstFit.good text saved.mission [] cat)
      (Habit.uniform _)⟩
  betaPrior := SituatedMissionTrial.Provisional.temperature
  horizon_pos := by decide

theorem startFacts : finish saved = ∅ := by
  ext x
  simp [finish,saved,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.held,LifecycleFirstFit.Example.ctx0,LifecycleFirstFit.Example.mission,
    LifecycleStart.start,LifecycleStart.row,LifecycleHoleContext.Filled]

theorem runThree : Agreement (finish saved) forecast original ∧
    tied saved (reduced (finish saved) forecast original) = SituatedNextMove.tied saved (by decide) original := by
  have h : Agreement (finish saved) forecast original := agrees _ _ _ rfl rfl
  exact ⟨h,sameTies _ _ _ _ h⟩

/-- Visible closure for the equal-THEN case. A nonempty handed build can
either add fact 2 or leave the start unchanged. Include untidy plans.
In this fixture each visible set is empty or {2}. The two square
memberships and the last index encode the partial build. -/
structure Node where
  x : Bool
  y : Bool
  a : Bool
  b : Bool
  phase : CascadeBuild.Phase
  last : Option I
  deriving DecidableEq
def next (s : Node) (u : Option I) : List Node :=
  let ⟨_,y,a,b,p,_⟩ := s
  if p = .building then
    match u with
    | some i => [⟨y,y,a || i == 0,b || i == 1,.building,some i⟩]
    | none => if a || b then [⟨y,y,a,b,.justHanded,none⟩,⟨y,true,a,b,.justHanded,none⟩]
              else [⟨y,y,a,b,.justHanded,none⟩]
  else [⟨y,y,a,b,.done,none⟩]

def expand (l : List Node) :=
  (l ++ l.flatMap fun s => [some 0,some 1,none].flatMap (next s)).dedup
def nodes := (expand^[4]) [⟨false,false,false,false,.building,none⟩]
def size (s : Node) := if s.last = none then 1 else 2

theorem counts : nodes.length * Fintype.card (H I) = 304 ∧
    (nodes.map size).sum = 23 ∧ expand nodes = nodes ∧
    Fintype.card (P (A := I) (T := 3)) = 27 := by
  decide +kernel

theorem support (p : B I) (y z : Facts) :
    0 < forecast.mass p y z ↔ z = y ∨
      p.phase = .justHanded ∧ p.squares ≠ ∅ ∧ z = insert 2 y := by
  by_cases phase : p.phase = .justHanded
  · have cases : p.squares = ∅ ∨ p.squares = {0} ∨ p.squares = {1} ∨ p.squares = {0,1} := by
      generalize p.squares = k
      revert k
      decide +kernel
    rcases cases with h|h|h|h
    · simp [forecast,SituatedHandOver.predict,phase,h,SituatedHandOver.units,
        SituatedHandOver.mass,SituatedHandOver.weight]
      split <;> simp_all
    · simp [forecast,SituatedHandOver.predict,phase,h,SituatedHandOver.units,
        SituatedHandOver.one,SituatedTypingChoice.Forecast.mix,SituatedHandOver.added,
        Finset.union_singleton]
      split_ifs <;> norm_num [SituatedTypingChoice.Forecast.chance,SituatedTypingChoice.Forecast.adequateValue, SituatedTypingChoice.Forecast.passing, provisional] <;> tauto
    · simp [forecast,SituatedHandOver.predict,phase,h,SituatedHandOver.units,
        SituatedHandOver.one,SituatedTypingChoice.Forecast.mix,SituatedHandOver.added,
        Finset.union_singleton]
      split_ifs <;> norm_num [SituatedTypingChoice.Forecast.chance,SituatedTypingChoice.Forecast.adequateValue, SituatedTypingChoice.Forecast.passing, provisional] <;> tauto
    · rw [forecast,SituatedHandOver.pair _ _ _ _ _ _ _ _ _ _ phase rfl 0 1 h (by decide)]
      simp [phase,h,SituatedHandOver.added,Finset.union_singleton]
      split_ifs <;> norm_num [SituatedTypingChoice.Forecast.chance,SituatedTypingChoice.Forecast.adequateValue, SituatedTypingChoice.Forecast.passing, provisional] <;> tauto
  · simp [forecast,SituatedHandOver.predict,phase]
    split <;> simp_all

end Example
end
end DarkTower.WarMachine.SituatedSmallState
