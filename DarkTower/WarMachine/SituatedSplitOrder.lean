import DarkTower.WarMachine.WholeClick
import DarkTower.WarMachine.SituatedAllowedPlans
namespace DarkTower.WarMachine.WholeClick.SplitExample
open scoped Classical
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyHorizon PolicyRollout
open SituatedNoReturn
open SituatedTypingChoice (Bits S O preference entropy)
open LifecycleClick (Action SavedOn ViewOn VerdictOn)
noncomputable section
local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => Decidable.decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] (q : EndPrediction V A Empty)
abbrev Fct := Finset Bool
def endCost (w : Finset V) (r : Finset V → ℝ) :=
  ∑ z : Finset V, r z * Real.log (r z / factWeight w z)

theorem finalRisk (w : Finset V) (σ : ℕ → M (A := A)) (n : ℕ) (p : B A) (r : Finset V → ℝ)
    (roll : rolloutState (model ∅ q) σ n = law q p r) (last : p.last = none)
    (nn : ∀ z, 0 ≤ r z) (total : ∑ z, r z = 1) :
    stepTerm (model ∅ q) σ n (preference w).mass =
      ↑(endCost w r + Real.log (1 / price (A := A) w ∅ n)) := by
  let c := price (A := A) w ∅ n
  have hc : 0 < c := pricePos _ _ _
  let f := predictedOutcome (model ∅ q) σ n
  let C := (preference (I := A) (J := Empty) w).mass n
  have pos (o : O V A Empty) : 0 < C o := div_pos (canonicalPlan_pos _ _ _) (by norm_num)
  have no : ¬ ∃ o, 0 < f o ∧ C o = 0 := fun ⟨o,_,e⟩ => (pos o).ne' e
  rw [stepTerm,ambiguity _ _ _ _ _ _ roll,if_pos last,EReal.coe_zero,add_zero,stepRisk,if_neg no]
  apply congrArg
  have eq (z : Finset V) : C (reading p z, none) = factWeight w z * c := by
    simp [C,preference,canonicalPlan,normalizePlan,PlanPreference,price,c,reading,factWeight]
    ring
  let part := fun o => if 0 < f o then f o * Real.log (f o / C o) else 0
  have all : ∑ o, part o = ∑ z, part (reading p z, none) := by
    symm
    apply Finset.sum_bij_ne_zero (fun z _ _ => (reading p z,none))
    · intros; simp
    · intro a _ _ b _ _ h
      exact congrArg (fun o => o.1.1.1) h
    · intro o _ h
      have e : f o ≠ 0 := by intro e; simp [part,e] at h
      unfold f at e
      rw [projected _ _ _ _ _ _ roll] at e
      split at e
      · rename_i h'
        cases v : o.2
        · exact ⟨o.1.1.1,Finset.mem_univ _,by rw [show (reading p o.1.1.1, none) = o from Prod.ext h'.symm v.symm]; exact h,Prod.ext h'.symm v.symm⟩
        · simp [verdict,last,v,noneDueMass] at e
      · contradiction
    · intros; rfl
  change ∑ o, part o = _
  rw [all,endCost,← one_mul (Real.log _),← total,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have fz : f (reading p z,none) = r z := by
    unfold f
    rw [projected _ _ _ _ _ _ roll]
    simp [reading,verdict,last,noneDueMass]
  simp only [part,fz,eq]
  rcases (nn z).eq_or_lt with h|h
  · simp [← h]
  · rw [if_pos h,total,← mul_add,← Real.log_mul (div_ne_zero h.ne' (weight_pos _ _).ne') (div_ne_zero one_ne_zero hc.ne')]
    congr 2
    ring

variable (idle : ∀ p y z, p.phase ≠ .justHanded ∨ p.squares = ∅ → q.mass p y z = if z = y then 1 else 0)
include idle in
theorem initialValue (w : Finset V) (i : A) (σ : ℕ → M (A := A))
    (first : σ 0 = .addSquare i) (rest : ∀ k, σ (k+1) = .handOver) :
    stepTerm (model ∅ q) σ 1 (preference w).mass =
        ↑(Real.log (1/2 / price (A := A) w ∅ 1)) + (entropy : EReal) := by
  obtain ⟨p,h,_,_,_,roll⟩ := addRoll ∅ q idle σ i first rest 0
  have hp : p.last ≠ none := by simp [h]
  let C := (preference (I := A) (J := Empty) w).mass 1
  let f := predictedOutcome (model ∅ q) σ 1
  have pos (o : O V A Empty) : 0 < C o := div_pos (canonicalPlan_pos _ _ _) (by norm_num)
  have no : ¬ ∃ o, 0 < f o ∧ C o = 0 := fun ⟨o,_,e⟩ => (pos o).ne' e
  rw [stepTerm,ambiguity _ _ _ _ _ _ roll,if_neg hp,stepRisk,if_neg no]
  congr 1
  apply congrArg
  let a : O V A Empty := (reading p ∅,some LifecycleHole.TypingVerdict.adequate)
  let b : O V A Empty := (reading p ∅,some LifecycleHole.TypingVerdict.inadequate)
  rw [← Finset.sum_sdiff (show ({a,b} : Finset (O V A Empty)) ⊆ Finset.univ by simp)]
  have diff : ∑ o ∈ Finset.univ \ {a,b}, (if 0 < f o then f o * Real.log (f o / C o) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro o ho
    have ne := (Finset.mem_sdiff.mp ho).2
    have zero : f o = 0 := by
      unfold f
      rw [projected _ _ _ _ _ _ roll]
      split
      · rename_i h
        by_cases eq : o.1.1.1 = ∅
        · rw [eq] at h
          cases d : o.2
          · simp [verdict,hp]
          · rename_i t
            cases t
            · exact (ne (Finset.mem_insert.mpr (.inl (Prod.ext h d)))).elim
            · exact (ne (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Prod.ext h d))))).elim
        · simp [point,eq]
      · rfl
    simp [zero]
  rw [diff,zero_add,Finset.sum_pair (show a ≠ b by simp [a,b])]
  have ea : f a = 1/2 := by simp [f,projected _ _ _ _ _ _ roll,a,reading,point,verdict,hp]
  have eb : f b = 1/2 := by simp [f,projected _ _ _ _ _ _ roll,b,reading,point,verdict,hp]
  dsimp only [f,C] at ea eb
  rw [ea,eb,if_pos (by norm_num),if_pos (by norm_num)]
  change 1/2 * Real.log (1/2 / price (A := A) w ∅ 1) + 1/2 * Real.log (1/2 / price (A := A) w ∅ 1) = _
  ring

def predictionAfter (i : A) :=
  q.mass (CascadeBuild.step .handOver (CascadeBuild.step (.addSquare i) start)) ∅

include idle in
theorem later (w : Finset V) (i : A) (σ : ℕ → M (A := A))
    (first : σ 0 = .addSquare i) (rest : ∀ k, σ (k+1) = .handOver) (n : ℕ) (hn : 1 < n) :
    stepTerm (model ∅ q) σ (n+1) (preference w).mass =
      ↑(endCost w (predictionAfter q i) + Real.log (1 / price (A := A) w ∅ (n+1))) := by
  obtain ⟨p,h,_,_,_,roll⟩ := addRoll ∅ q idle σ i first rest n
  rw [if_neg (show n ≠ 0 by omega)] at h
  have eq : (if n ≤ 1 then point ∅ else predictionAfter q i) = predictionAfter q i := by
    split
    · omega
    · rfl
  change rolloutState (model ∅ q) σ (n+1) = law q p (if n ≤ 1 then point ∅ else predictionAfter q i) at roll
  rw [eq] at roll
  exact finalRisk q _ _ _ _ _ roll h (q.nonneg _ _) (q.rowsum _ _)

include idle in
theorem scores (s : SavedOn V) (g : Finset A → Finset Empty → Prop) (i j : A)
    (fixed : LifecycleClick.finish s = ∅) :
    let t := SituatedFitRow.buildTrial s q g (show 2 ≤ 4 by decide)
    G t (LifecycleClick.finish s) (add i) < G t (LifecycleClick.finish s) (add j) ↔
      endCost (SituatedMissionTrial.wanted s) (predictionAfter q i) < endCost (SituatedMissionTrial.wanted s) (predictionAfter q j) := by
  intro t
  rw [evaluated _ _ q rfl rfl,evaluated _ _ q rfl rfl]
  let w := SituatedMissionTrial.wanted s
  let seq := fun k : A => policySeq (show 0 < 4 by decide) (add k)
  have first (k : A) : seq k 0 = .addSquare k := rfl
  have rest (k : A) (n : ℕ) : seq k (n+1) = .handOver := by
    simp [seq,policySeq,add]
  let term := fun k n => stepTerm (model ∅ q) (seq k) n (preference w).mass
  change (∑ n : Fin 4, stepTerm (model (LifecycleClick.finish s) q) (seq i) (n.val+1) (preference w).mass) <
      (∑ n : Fin 4, stepTerm (model (LifecycleClick.finish s) q) (seq j) (n.val+1) (preference w).mass) ↔ _
  rw [fixed,Fin.sum_univ_four,Fin.sum_univ_four]
  change term i 1 + term i 2 + term i 3 + term i 4 < term j 1 + term j 2 + term j 3 + term j 4 ↔ _
  have early (k : A) : term k 2 = ↑(Real.log (1 / price (A := A) w ∅ 2)) := by
    obtain ⟨p,h,_,_,_,roll⟩ := addRoll ∅ q idle _ k (first k) (rest k) 1
    exact (stepBound _ _ _ _ _ _ _ roll (by intro z _; simp)
      (by intro z; simp [point]; split <;> norm_num)).2 (by simp [h]) rfl
  have firstValue (k : A) : term k 1 = ↑(Real.log (1/2 / price (A := A) w ∅ 1) + SituatedTypingChoice.entropy) := by
    rw [EReal.coe_add]
    exact initialValue q idle _ k _ (first k) (rest k)
  have late (k : A) (n : ℕ) (hn : 1 < n) :
      term k (n+1) = ↑(endCost w (predictionAfter q k) + Real.log (1 / price (A := A) w ∅ (n+1))) :=
    later q idle _ k _ (first k) (rest k) n hn
  rw [firstValue,firstValue,early,early,late _ 2 (by decide),late _ 2 (by decide),late _ 3 (by decide),late _ 3 (by decide)]
  simp only [← EReal.coe_add,EReal.coe_lt_coe_iff]
  dsimp only [w]
  constructor <;> intro h <;> linarith

include idle in
theorem cheaper (s : SavedOn V) (g : Finset A → Finset Empty → Prop) (i j : A)
    (fixed : LifecycleClick.finish s = ∅)
    (better : endCost (SituatedMissionTrial.wanted s) (predictionAfter q i) <
      endCost (SituatedMissionTrial.wanted s) (predictionAfter q j)) :
    let t := SituatedFitRow.buildTrial s q g (show 2 ≤ 4 by decide)
    G t (LifecycleClick.finish s) (add i) < G t (LifecycleClick.finish s) (add j) :=
  (scores q idle s g i j fixed).mpr better

theorem splitCost (r : Fct → ℝ)
    (eq : ∀ z, r z = (if z = ∅ then 46943/60000 else 0) +
      (if z = {true} then 549/20000 else 0) + (if z = {false} then 489/20000 else 0) +
      (if z = {true,false} then 9943/60000 else 0)) :
    endCost Finset.univ r < -(3/5) := by
  have lg (x : ℝ) (hx : 0 < x) (h : x < 1/32) : Real.log x < -3 := by
    have e := Real.log_lt_log hx h
    rw [Real.log_div one_ne_zero (by norm_num : (32:ℝ) ≠ 0),Real.log_one,
      show (32:ℝ) = 2^5 by norm_num,Real.log_pow] at e
    norm_num at e
    linarith [Real.log_two_gt_d9]
  have all : (Finset.univ : Finset Fct) = {∅,{true},{false},{true,false}} := by decide +kernel
  unfold endCost
  rw [all,Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),
    Finset.sum_pair (by decide +kernel)]
  simp only [eq]
  norm_num [factWeight,factBase,show (∅ : Fct) ≠ {true,false} by decide +kernel,
    show ({true} : Fct) ≠ {true,false} by decide +kernel,show ({false} : Fct) ≠ {true,false} by decide +kernel,
    show ({true,false} : Fct) ≠ {true} by decide +kernel]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 46943/60000),
    lg (549/20000/3) (by norm_num) (by norm_num),lg (489/20000/3) (by norm_num) (by norm_num),
    lg (9943/60000/9) (by norm_num) (by norm_num)]

theorem requestCost (r : Fct → ℝ)
    (eq : ∀ z, r z = (if z = ∅ then 91/100 else 0) + (if z = {true,false} then 9/100 else 0)) :
    -(3/5) < endCost Finset.univ r := by
  have lg : -5 < Real.log (9/100/9) := by
    have e := Real.log_lt_log (by norm_num : (0:ℝ) < 1/128) (by norm_num : (1:ℝ)/128 < 9/100/9)
    rw [Real.log_div one_ne_zero (by norm_num : (128:ℝ) ≠ 0),Real.log_one,
      show (128:ℝ) = 2^7 by norm_num,Real.log_pow] at e
    norm_num at e
    linarith [Real.log_two_lt_d9]
  have all : (Finset.univ : Finset Fct) = {∅,{true},{false},{true,false}} := by decide +kernel
  unfold endCost
  rw [all,Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),
    Finset.sum_pair (by decide +kernel)]
  simp only [eq]
  norm_num [factWeight,factBase,show (∅ : Fct) ≠ {true,false} by decide +kernel,
    show ({true} : Fct) ≠ {true,false} by decide +kernel,show ({false} : Fct) ≠ {true,false} by decide +kernel,
    show ({true,false} : Fct) ≠ {true} by decide +kernel]
  have v := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (91/100)⁻¹)
  rw [Real.log_inv] at v
  linarith

/-- At most one addition per allowed plan. Equal scores give equal first
move masses here because each addition has exactly one continuation. -/
theorem firstMass (s : SavedOn V) (g : Finset A → Finset Empty → Prop)
    (forbid : ∀ sq, g sq ∅ → ∀ i ∈ sq, ∀ j ∈ sq, i = j) (i : A) :
    let t := SituatedFitRow.buildTrial s q g (show 2 ≤ 4 by decide)
    t.actionMass (seen (LifecycleClick.finish s)) t.betaPrior 0 (by decide) (.addSquare i) =
      t.policyPosterior (seen (LifecycleClick.finish s)) t.betaPrior 0 (add i) := by
  intro t
  rw [Trial.actionMass,Finset.sum_eq_single (add i)]
  · simp [add]
  · intro pi _ ne
    split
    · rename_i h
      change pi 0 = .addSquare i at h
      by_cases ok : Allowable g pi
      · exfalso
        apply ne
        obtain ⟨xs,nd,lt,good,eq⟩ := (SituatedAllowedPlans.form g pi).mp ok
        have small : ∀ u ∈ xs, ∀ v ∈ xs, u = v := by
          intro u hu v hv
          exact forbid _ good u (by simp [hu]) v (by simp [hv])
        cases xs with
        | nil => simp [SituatedAllowedPlans.moves,List.ofFn_succ,h] at eq
        | cons a xs =>
          cases xs with
          | nil =>
            apply List.ofFn_injective
            rw [eq]
            have first := congrArg List.head? eq
            simp [SituatedAllowedPlans.moves,List.ofFn_succ,h] at first
            subst a
            simp [SituatedAllowedPlans.moves,List.ofFn_succ,add]
          | cons b xs =>
            exact ((List.nodup_cons.mp nd).1 ((small a (by simp) b (by simp)) ▸ List.mem_cons_self)).elim
      · rw [policyPosterior_of_not_allowable t g (Habit.uniform _) rfl _ _ _ _ ok]
    · rfl
  · simp

include idle in
theorem tiedAt (s : SavedOn V) (g : Finset A → Finset Empty → Prop)
    (empty : g ∅ ∅) (one : ∀ i, g {i} ∅)
    (forbid : ∀ sq, g sq ∅ → ∀ i ∈ sq, ∀ j ∈ sq, i = j)
    (pos : ∀ p y z, 0 < q.mass p y z → y ⊆ z)
    (fixed : LifecycleClick.finish s = ∅) (i : A) :
    .addSquare i ∈ SituatedNextMove.tied s (show 2 ≤ 4 by decide) (SituatedFitRow.buildTrial s q g (show 2 ≤ 4 by decide)) ↔
      ∀ j, endCost (SituatedMissionTrial.wanted s) (predictionAfter q i) ≤
        endCost (SituatedMissionTrial.wanted s) (predictionAfter q j) := by
  let ht : 2 ≤ 4 := by decide
  let t := SituatedFitRow.buildTrial s q g ht
  let x := LifecycleClick.finish s
  have eq := weightValue t x g rfl rfl (zeroF _ _ q rfl)
  have handlt (k : A) := ScoreOrder ht s g q idle pos k
  have top : ∀ p, weight t x p ≠ ⊤ := by
    intro p
    by_cases h : Allowable g p
    · rw [eq _ h]
      have h' := EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr (bot_lt_iff_ne_bot.mpr
        (finiteG t x (SituatedTypingChoice.preferenceSum _) rfl p)))
      simpa using h'.ne
    · unfold weight
      rw [show t.gen.E = buildHabit g (Habit.uniform _) from rfl,extendedPolicyWeight_of_not_allowable _ _ _ _ _ _ h]
      simp
  have norm : (∑ p, weight t x p) ≠ 0 := by
    apply ne_of_gt
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := weight t x) (fun _ _ => zero_le) (Finset.mem_univ (add i)))
    rw [eq _ (supported ht g empty i (one i)).2]
    simpa using EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr ((handlt i).trans_le le_top))
  have earlier (j k : A) :
      t.actionMass (seen x) t.betaPrior 0 (by decide) (.addSquare j) <
        t.actionMass (seen x) t.betaPrior 0 (by decide) (.addSquare k) ↔
      endCost (SituatedMissionTrial.wanted s) (predictionAfter q k) <
        endCost (SituatedMissionTrial.wanted s) (predictionAfter q j) := by
    rw [firstMass q s g forbid,firstMass q s g forbid]
    have compare := scores q idle s g k j fixed
    dsimp only at compare
    rw [← compare]
    change weight t x (add j) / (∑ p, weight t x p) < weight t x (add k) / (∑ p, weight t x p) ↔ _
    rw [eq _ (supported ht g empty j (one j)).2,eq _ (supported ht g empty k (one k)).2]
    have hi : (∑ p, weight t x p) ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun k _ => top k)
    constructor
    · intro lt
      apply EReal.neg_lt_neg_iff.mp
      exact EReal.exp_strictMono.lt_iff_lt.mp (lt_of_not_ge fun ge =>
        (not_lt_of_ge (ENNReal.div_le_div_right ge _)) lt)
    · intro lt
      exact ENNReal.div_lt_div_right norm hi (EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr lt))
  rw [SituatedNextMove.greatest]
  constructor
  · intro h j
    exact le_of_not_gt fun bad => (not_lt_of_ge (h (.addSquare j))) ((earlier i j).mpr bad)
  · intro h u
    cases u with
    | addJoining e => exact e.elim
    | addSquare j => exact le_of_not_gt fun bad => (not_lt_of_ge (h j)) ((earlier i j).mp bad)
    | handOver =>
      change t.actionMass (seen x) t.betaPrior 0 (by decide) .handOver ≤ t.actionMass (seen x) t.betaPrior 0 (by decide) (.addSquare i)
      rw [firstMass q s g forbid,handMass ht t x g rfl]
      change weight t x hand / (∑ p, weight t x p) ≤ weight t x (add i) / (∑ p, weight t x p)
      apply le_of_lt
      apply ENNReal.div_lt_div_right norm (ENNReal.sum_ne_top.mpr (fun k _ => top k))
      rw [eq _ (supported ht g empty i (one i)).1,eq _ (supported ht g empty i (one i)).2]
      exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr (handlt i))

section PartialFit
open SituatedSplitRow (Candidate)
variable (v : ViewOn V) (s : SavedOn V) (p : LifecyclePatternInput.FittedPattern V)

abbrev picks := SituatedSplitRow.Entry (([] : LifecycleFirstFit.Catalogue V)) {p.rowId} {Sum.inl p.rowId}
def askOne : picks p := .inl (.inr ⟨p.rowId,by simp⟩)
def divideOne : picks p := .inr ⟨.inl p.rowId,by simp⟩
def pickDist := SituatedSplitRow.prediction v s (([] : LifecycleFirstFit.Catalogue V)) {p.rowId} {Sum.inl p.rowId}
def pickOK := SituatedSplitRow.allowed v s (([] : LifecycleFirstFit.Catalogue V)) {p.rowId} {Sum.inl p.rowId}

theorem two (k : picks p) : k = askOne p ∨ k = divideOne p := by
  rcases k with (i|⟨r,h⟩)|⟨j,h⟩
  · exact Fin.elim0 i
  · simp only [Finset.mem_singleton] at h; subst r; exact .inl rfl
  · simp only [Finset.mem_singleton] at h; subst j; exact .inr rfl

theorem oneRowOnly (sq : Finset (picks p)) (ok : pickOK v s p sq ∅) :
    ∀ i ∈ sq, ∀ j ∈ sq, i = j := by
  intro i hi j hj
  apply SituatedSplitRow.onePerRow _ _ _ _ _ ok hi hj
  rcases two p i with rfl|rfl <;> rcases two p j with rfl|rfl <;> rfl

theorem pickIdle (none : SituatedHandOver.attempts v s = ∅)
    (d : B (picks p)) (y z : Finset V)
    (hp : d.phase ≠ .justHanded ∨ d.squares = ∅) :
    (pickDist v s p).mass d y z = if z = y then 1 else 0 := by
  rcases hp with a|a
  · simp [pickDist,SituatedSplitRow.prediction,SituatedSplitRow.ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,a]
  · simp [pickDist,SituatedSplitRow.prediction,SituatedSplitRow.ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,SituatedSplitRow.active,SituatedSplitRow.remaining,none,a,
      SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight]

theorem pickPos (d : B (picks p)) (y z : Finset V)
    (hp : 0 < (pickDist v s p).mass d y z) : y ⊆ z := by
  simp only [pickDist,SituatedSplitRow.prediction] at hp
  split at hp
  · exact preserves _ _ _ _ _ _ _ _ _ _ hp
  · by_contra bad
    apply lt_irrefl (0:ℝ)
    apply hp.trans_le
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro gains _
    have zero : (SituatedSplitRow.ordinary s (([] : LifecycleFirstFit.Catalogue V)) {p.rowId}
        (SituatedSplitRow.remaining v s (([] : LifecycleFirstFit.Catalogue V)) {p.rowId} {Sum.inl p.rowId} d)).mass
        (SituatedSplitRow.project (([] : LifecycleFirstFit.Catalogue V)) {p.rowId} {Sum.inl p.rowId} d)
        (y ∪ Finset.univ.biUnion gains) z = 0 := by
      apply le_antisymm _ (EndPrediction.nonneg _ _ _ _)
      apply le_of_not_gt
      intro hit
      exact bad (Finset.subset_union_left.trans (preserves _ _ _ _ _ _ _ _ _ _ hit))
    rw [zero,mul_zero]

theorem ordinaryDist (none : SituatedHandOver.attempts v s = ∅)
    (k : SituatedFitRow.Entry (([] : LifecycleFirstFit.Catalogue V)) {p.rowId}) (z : Finset V) :
    predictionAfter (pickDist v s p) (.inl k) z =
    SituatedTypingChoice.Forecast.mix
      (SituatedSplitRow.q s (([] : LifecycleFirstFit.Catalogue V)) {p.rowId} k) ∅
      (SituatedFitRow.yields (([] : LifecycleFirstFit.Catalogue V)) s {p.rowId} k) z := by
  simp [predictionAfter,pickDist,SituatedSplitRow.prediction,SituatedSplitRow.active,
    SituatedSplitRow.ordinary,SituatedSplitRow.project,SituatedSplitRow.remaining,
    SituatedHandOver.predict,SituatedHandOver.units,CascadeBuild.step,start,none]
  rw [show ({x : SituatedFitRow.Entry (([] : LifecycleFirstFit.Catalogue V)) {p.rowId} | x = k} : Finset _) = {k} by ext; simp]
  rw [Finset.image_singleton,SituatedHandOver.one]
  rfl

theorem splitDist (none : SituatedHandOver.attempts v s = ∅) (z : Finset V) :
    predictionAfter (pickDist v s p) (divideOne p) z =
      SituatedSplitRow.chanceFor v s (.inl p.rowId) z := by
  simp [predictionAfter,pickDist,SituatedSplitRow.prediction,SituatedSplitRow.active,
    SituatedSplitRow.ordinary,SituatedSplitRow.project,SituatedSplitRow.remaining,
    SituatedHandOver.predict,SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,
    divideOne,CascadeBuild.step,start,none]
  have eq : (default : ↥({Sum.inl p.rowId} : Finset (Candidate V))) =
      ⟨.inl p.rowId,by simp⟩ := Subsingleton.elim _ _
  rw [if_pos eq]
  let ix := ({i ∈ ({Sum.inl p.rowId} : Finset (Candidate V)).attach | Sum.inr i ∈
      ({divideOne p} : Finset (picks p))})
  have one (i j : ↥ix) : i = j := by
    apply Subtype.ext
    apply Subsingleton.elim
  let k : ↥ix := ⟨⟨.inl p.rowId,by simp⟩,by simp [ix,divideOne]⟩
  have union (x : ↥ix → Finset V) (i : ↥ix) : Finset.univ.biUnion x = x i := by
    ext y
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨fun ⟨j,h⟩ => (one j i) ▸ h,fun h => ⟨i,h⟩⟩
  rw [Finset.sum_eq_single (fun _ => z)]
  · have u : Finset.univ.biUnion (fun _ : ↥ix => z) = z := union _ k
    split
    case isFalse h => exact (h u.symm).elim
    change (∏ x : ↥ix, SituatedSplitRow.chanceFor v s x.val.val z) = _
    rw [Finset.prod_eq_single k]
    · intro i _ h; exact (h (one i k)).elim
    · simp
  · intro x _ ne
    have neq : z ≠ Finset.univ.biUnion x := by
      intro h
      apply ne
      funext i
      exact (union x i).symm.trans h.symm
    split
    · rename_i h; exact (neq h).elim
    · rfl
  · simp

theorem sameQuestion (none : SituatedHandOver.attempts v s = ∅)
    (fresh : SituatedSplitRow.typingChance s p.rowId = SituatedHandOver.added)
    (w : Finset V) :
    endCost w (predictionAfter (pickDist v s p) (askOne p)) =
      endCost w (predictionAfter (pickDist v s p) (divideOne p)) := by
  let goal := s.mission.wantOf p.rowId
  have a : predictionAfter (pickDist v s p) (askOne p) =
      SituatedTypingChoice.Forecast.mix (1/4) ∅ goal := by
    funext z
    rw [askOne,ordinaryDist v s p none]
    simp only [SituatedSplitRow.q,SituatedFitRow.yields,Sum.elim_inr,fresh,SituatedHandOver.added,
      SituatedTypingChoice.Forecast.fresh,goal]
  have d : predictionAfter (pickDist v s p) (divideOne p) =
      SituatedTypingChoice.Forecast.mix (1/4) ∅ goal := by
    funext z
    rw [splitDist v s p none]
    simp only [SituatedSplitRow.chanceFor,SituatedHandOver.added,SituatedTypingChoice.Forecast.fresh,goal]
  rw [a,d]

theorem asking (no : SituatedHandOver.attempts v s = ∅)
    (fresh : SituatedSplitRow.typingChance s p.rowId = SituatedHandOver.added)
    (fixed : LifecycleClick.finish s = ∅)
    :
    let ht : 2 ≤ 4 := by decide
    SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s (pickDist v s p) (pickOK v s p) ht) =
      {.addSquare (askOne p),.addSquare (divideOne p)} := by
  intro ht
  let d := pickDist v s p
  let g := pickOK v s p
  have empty : g ∅ ∅ := by simp [g,pickOK,SituatedSplitRow.allowed]
  have one (i : picks p) : g {i} ∅ := by
    rcases two p i with rfl|rfl
    · simp [g,pickOK,SituatedSplitRow.allowed,askOne]
    · simp [g,pickOK,SituatedSplitRow.allowed,divideOne,SituatedSplitRow.readyEntry]
  have costs := sameQuestion v s p no fresh (SituatedMissionTrial.wanted s)
  have noHand := comparison ht s g d (askOne p) empty (one _)
    (ScoreOrder ht s g d (pickIdle v s p no) (pickPos v s p) _)
  have claim (i : picks p) := tiedAt d (pickIdle v s p no) s g empty one
    (oneRowOnly v s p) (pickPos v s p) fixed i
  have left : .addSquare (askOne p) ∈ SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s d g ht) :=
    (claim _).mpr fun j => by
      rcases two p j with rfl|rfl
      · exact le_rfl
      · exact costs.le
  have right : .addSquare (divideOne p) ∈ SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s d g ht) :=
    (claim _).mpr fun j => by
      rw [← costs]
      exact (claim _).mp left j
  ext u
  change u ∈ SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s d g ht) ↔ _
  constructor
  · intro h
    cases u with
    | handOver => exact (noHand h).elim
    | addJoining e => exact e.elim
    | addSquare k =>
      rcases two p k with rfl|rfl
      · simp
      · simp
  · intro h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact left
    · rw [Finset.mem_singleton.mp h]; exact right

theorem narrowChoice (ps : Supply V) (cat : SituatedMove.catalogue v s ps = .inr (([] : LifecycleFirstFit.Catalogue V)))
    (openRow : LifecycleClick.delivered s = false)
    (no : SituatedHandOver.attempts v s = ∅)
    (fresh : SituatedSplitRow.typingChance s p.rowId = SituatedHandOver.added)
    (fixed : LifecycleClick.finish s = ∅)
    (extra : SituatedNextMove.extra v s = [Sum.inl p.rowId])
    (ordinary : SituatedFitRow.requests v s = {p.rowId})
    (order : SituatedNextMove.ordered v s =
      [.askSplit p.rowId,.fitRow p.rowId]) :
    WholeClick.plan s v ps = .act (.askSplit p.rowId)
      [some (.askSplit p.rowId),some (.fitRow p.rowId)] [] := by
  let ht : 2 ≤ 4 := by decide
  let l := ([] : LifecycleFirstFit.Catalogue V)
  let hand := SituatedMove.inHand v s ps l cat
  have best := asking v s p no fresh fixed
  have win : SituatedNextMove.winners v l s ht hand =
      {some (.fitRow p.rowId),some (.askSplit p.rowId)} := by
    rw [SituatedNextMove.winners,if_neg (by simp [extra])]
    unfold SituatedSplitRow.trial
    let take := fun (rs : Finset String) (items : List (Candidate V)) =>
      (SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s
        (SituatedSplitRow.prediction v s l rs items.toFinset)
        (SituatedSplitRow.allowed v s l rs items.toFinset) ht)).image
          (SituatedNextMove.translate (SituatedNextMove.extendedAction l rs items.toFinset))
    change take (SituatedFitRow.requests v s) (SituatedNextMove.extra v s) = _
    rw [ordinary,extra]
    unfold take
    rw [show [Sum.inl p.rowId].toFinset = ({Sum.inl p.rowId} : Finset (Candidate V)) by simp]
    change (SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s (pickDist v s p) (pickOK v s p) ht)).image _ = _
    rw [best,Finset.image_insert,Finset.image_singleton]
    rfl
  have add : SituatedNextMove.additions v l s ht hand = {.fitRow p.rowId,.askSplit p.rowId} := by
    simp [SituatedNextMove.additions,win]
  rw [WholeClick.plan,SituatedMove.resolved _ _ _ _ openRow cat]
  change SituatedMove.move v s ht hand = _
  unfold SituatedMove.move SituatedNextMove.choose
  simp [openRow,order,add,win,SituatedNextMove.first,SituatedMove.ties]

end PartialFit

theorem topChoice (s : SavedOn V) (g : Finset A → Finset Empty → Prop)
    (i j : A) (empty : g ∅ ∅) (one : g {i} ∅) (other : g {j} ∅)
    (all : ∀ k, k = i ∨ k = j)
    (forbid : ∀ k l, g {k,l} ∅ → k = l)
    (best : let t := SituatedFitRow.buildTrial s q g (show 2 ≤ 4 by decide)
      G t (LifecycleClick.finish s) (add i) < G t (LifecycleClick.finish s) (add j))
    (beats : let t := SituatedFitRow.buildTrial s q g (show 2 ≤ 4 by decide)
      G t (LifecycleClick.finish s) (add i) < G t (LifecycleClick.finish s) hand) :
    SituatedNextMove.tied s (show 2 ≤ 4 by decide) (SituatedFitRow.buildTrial s q g (show 2 ≤ 4 by decide)) =
      {.addSquare i} := by
  let ht : 2 ≤ 4 := by decide
  let t := SituatedFitRow.buildTrial s q g ht
  let x := LifecycleClick.finish s
  have n := comparison ht s g q i empty one beats
  have second : .addSquare j ∉ SituatedNextMove.tied s ht t := by
    rw [SituatedNextMove.greatest]
    intro win
    have eq := weightValue t x g rfl rfl (zeroF _ _ q rfl)
    have pos : 0 < weight t x (add i) := by
      rw [eq _ (supported ht g empty i one).2]
      have h := EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr (beats.trans_le le_top))
      simpa using h
    have top : ∀ p, weight t x p ≠ ⊤ := by
      intro p
      by_cases h : Allowable g p
      · rw [eq _ h]
        have h' := EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr (bot_lt_iff_ne_bot.mpr
          (finiteG t x (SituatedTypingChoice.preferenceSum _) rfl p)))
        simpa using h'.ne
      · unfold weight
        rw [show t.gen.E = buildHabit g (Habit.uniform _) from rfl,extendedPolicyWeight_of_not_allowable _ _ _ _ _ _ h]
        simp
    have norm : (∑ p, weight t x p) ≠ 0 :=
      (pos.trans_le (Finset.single_le_sum (f := weight t x) (fun _ _ => zero_le) (Finset.mem_univ _))).ne'
    have h := win (.addSquare i)
    apply not_lt_of_ge ((additionMass ht t x i).trans h)
    rw [Trial.actionMass,Finset.sum_eq_single (add j)]
    · simp only [add,if_true]
      change weight t x (add j) / (∑ p, weight t x p) < weight t x (add i) / (∑ p, weight t x p)
      apply ENNReal.div_lt_div_right norm (ENNReal.sum_ne_top.mpr (fun k _ => top k))
      rw [eq _ (supported ht g empty j other).2,eq _ (supported ht g empty i one).2]
      exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr best)
    · intro p _ ne
      split
      · rename_i h
        by_cases ok : Allowable g p
        · exfalso
          apply ne
          have defn : List.ofFn p = [.addSquare j,.handOver,.handOver,.handOver] := by
            have tidy := ok.2.1
            have seq : List.ofFn p = [p 0,p 1,p 2,p 3] := by simp [List.ofFn_succ]
            have good := ok.2.2
            unfold built stateOf at good
            rw [seq] at tidy good ⊢
            change p 0 = .addSquare j at h
            rw [h] at tidy good ⊢
            have clash (a b : A) (ha : a ≠ j) (hb : b ≠ j) (h : b ≠ a) : False := by
              exact h ((all b).resolve_right hb |>.trans ((all a).resolve_right ha).symm)
            cases a : p 1 <;> cases b : p 2 <;> cases c : p 3 <;>
              simp [a,b,c,tidy_cons,start,CascadeBuild.step,Fresh] at tidy ⊢
            all_goals try contradiction
            all_goals simp [a,b,c,run,start,CascadeBuild.step] at good
            all_goals simp [Tidy] at tidy
            all_goals first | exact clash _ _ tidy.1 tidy.2.2 tidy.2.1 | exact clash _ _ tidy.1 tidy.2.1.2 tidy.2.1.1 | exact tidy (forbid _ _ good)
          apply List.ofFn_injective
          rw [defn]
          simp [List.ofFn_succ,add]
        · rw [policyPosterior_of_not_allowable t g (Habit.uniform _) rfl _ _ _ _ ok]
      · rfl
    · simp
  have only (u : M (A := A)) (h : u ∈ SituatedNextMove.tied s ht t) : u = .addSquare i := by
    cases u with
    | handOver => exact (n h).elim
    | addJoining e => exact e.elim
    | addSquare k =>
      rcases all k with rfl|rfl
      · rfl
      exact (second h).elim
  obtain ⟨u,h⟩ := SituatedNextMove.someMove s ht t
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨only _ h ▸ h,only⟩

open SituatedSplitRow (Candidate Entry)
variable (v : ViewOn Bool) (s : SavedOn Bool) (item : Candidate Bool)
abbrev oneSet := ({ "initial" } : Finset String)
abbrev items (item : Candidate Bool) := ({item} : Finset (Candidate Bool))
abbrev options (item : Candidate Bool) := Entry [] oneSet (items item)
def request (item : Candidate Bool) : options item := .inl (.inr ⟨"initial",by simp⟩)
def choice (item : Candidate Bool) : options item := .inr ⟨item,by simp [items]⟩
def planDist := SituatedSplitRow.prediction v s [] oneSet (items item)
def good := SituatedSplitRow.allowed v s [] oneSet (items item)

theorem entries (k : options item) : k = choice item ∨ k = request item := by
  rcases k with (i|⟨r,h⟩)|⟨p,h⟩
  · exact Fin.elim0 i
  · simp only [oneSet,Finset.mem_singleton] at h
    subst r; exact .inr rfl
  · simp only [items,Finset.mem_singleton] at h
    subst p; exact .inl rfl

theorem single (k l : options item) (eq : SituatedSplitRow.rowId item = "initial")
    (ok : good v s item {k,l} ∅) : k = l := by
  apply SituatedSplitRow.onePerRow _ _ _ _ _ ok (by simp) (by simp)
  rcases entries item k with rfl|rfl <;> rcases entries item l with rfl|rfl <;>
    simp [choice,request,SituatedSplitRow.owner,SituatedFitRow.owner,eq]

theorem idleDist (none : SituatedHandOver.attempts v s = ∅)
    (p : B (options item)) (y z : Fct)
    (hp : p.phase ≠ .justHanded ∨ p.squares = ∅) :
    (planDist v s item).mass p y z = if z = y then 1 else 0 := by
  rcases hp with a|a
  · simp [planDist,SituatedSplitRow.prediction,SituatedSplitRow.ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,a]
  · simp [planDist,SituatedSplitRow.prediction,SituatedSplitRow.ordinary,SituatedHandOver.predict,
      SituatedSplitRow.project,SituatedSplitRow.active,SituatedSplitRow.remaining,none,a,
      SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight]

theorem posDist (p : B (options item)) (y z : Fct)
    (hp : 0 < (planDist v s item).mass p y z) : y ⊆ z := by
  simp only [planDist,SituatedSplitRow.prediction] at hp
  split at hp
  · exact preserves _ _ _ _ _ _ _ _ _ _ hp
  · by_contra bad
    apply lt_irrefl (0:ℝ)
    apply hp.trans_le
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro gains _
    have zero : (SituatedSplitRow.ordinary s [] oneSet (SituatedSplitRow.remaining v s [] oneSet (items item) p)).mass
        (SituatedSplitRow.project [] oneSet (items item) p) (y ∪ Finset.univ.biUnion gains) z = 0 := by
      apply le_antisymm _ (EndPrediction.nonneg _ _ _ _)
      apply le_of_not_gt
      intro hit
      exact bad (Finset.subset_union_left.trans (preserves _ _ _ _ _ _ _ _ _ _ hit))
    rw [zero,mul_zero]

theorem requestDist (none : SituatedHandOver.attempts v s = ∅)
    (q : SituatedSplitRow.typingChance s "initial" = 9/100)
    (facts : s.mission.wantOf "initial" = {true,false}) (z : Fct) :
    predictionAfter (planDist v s item) (request item) z =
      (if z = ∅ then 91/100 else 0) + (if z = {true,false} then 9/100 else 0) := by
  have only : Finset.univ.filter (fun x : SituatedSplitRow.Base [] oneSet => Sum.inl x ∈ ({request item} : Finset (options item))) = {Sum.inr ⟨"initial",by simp⟩} := by
    ext x; simp [request]
  simp [predictionAfter,planDist,SituatedSplitRow.prediction,SituatedSplitRow.active,
    SituatedSplitRow.ordinary,SituatedSplitRow.project,SituatedSplitRow.remaining,
    SituatedHandOver.predict,SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,
    SituatedSplitRow.q,SituatedFitRow.yields,request,CascadeBuild.step,start,none]
  rw [show ({x : SituatedSplitRow.Base [] oneSet | x = Sum.inr ⟨"initial",by simp⟩} : Finset _) = {Sum.inr ⟨"initial",by simp⟩} by ext; simp]
  rw [Finset.image_singleton,show ({Sum.inr (Sum.inr ⟨"initial",by simp⟩)} : Finset (String ⊕ SituatedSplitRow.Base [] oneSet)) =
    insert (Sum.inr (Sum.inr ⟨"initial",by simp⟩)) ∅ by simp,Finset.sum_powerset_insert (by simp)]
  simp [q,facts]
  split_ifs <;> ring

theorem requestFull (none : SituatedHandOver.attempts v s = ∅)
    (q : SituatedSplitRow.typingChance s "initial" = 1/4)
    (facts : s.mission.wantOf "initial" = {true,false}) (z : Fct) :
    predictionAfter (planDist v s item) (request item) z =
      (if z = ∅ then 3/4 else 0) + (if z = {true,false} then 1/4 else 0) := by
  have only : Finset.univ.filter (fun x : SituatedSplitRow.Base [] oneSet => Sum.inl x ∈ ({request item} : Finset (options item))) = {Sum.inr ⟨"initial",by simp⟩} := by
    ext x; simp [request]
  simp [predictionAfter,planDist,SituatedSplitRow.prediction,SituatedSplitRow.active,
    SituatedSplitRow.ordinary,SituatedSplitRow.project,SituatedSplitRow.remaining,
    SituatedHandOver.predict,SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,
    SituatedSplitRow.q,SituatedFitRow.yields,request,CascadeBuild.step,start,none]
  rw [show ({x : SituatedSplitRow.Base [] oneSet | x = Sum.inr ⟨"initial",by simp⟩} : Finset _) = {Sum.inr ⟨"initial",by simp⟩} by ext; simp]
  rw [Finset.image_singleton,show ({Sum.inr (Sum.inr ⟨"initial",by simp⟩)} : Finset (String ⊕ SituatedSplitRow.Base [] oneSet)) =
    insert (Sum.inr (Sum.inr ⟨"initial",by simp⟩)) ∅ by simp,Finset.sum_powerset_insert (by simp)]
  simp [q,facts]
  split_ifs <;> ring

theorem choiceDist (none : SituatedHandOver.attempts v s = ∅) (z : Fct) :
    predictionAfter (planDist v s item) (choice item) z =
      SituatedSplitRow.chanceFor v s item z := by
  simp [predictionAfter,planDist,SituatedSplitRow.prediction,SituatedSplitRow.active,
    SituatedSplitRow.ordinary,SituatedSplitRow.project,SituatedSplitRow.remaining,
    SituatedHandOver.predict,SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,
    choice,CascadeBuild.step,start,none,items]
  have eq : (default : ↥(items item)) = ⟨item,by simp [items]⟩ := Subsingleton.elim _ _
  rw [if_pos eq]
  let ix := ({i ∈ ({item} : Finset (Candidate Bool)).attach | Sum.inr i ∈
      ({Sum.inr ⟨item,by simp [items]⟩} : Finset (options item))})
  have one (i j : ↥ix) : i = j := by
    apply Subtype.ext
    apply Subsingleton.elim
  let k : ↥ix := ⟨⟨item,by simp⟩,by simp [ix]⟩
  have union (x : ↥ix → Fct) (i : ↥ix) : Finset.univ.biUnion x = x i := by
    ext y
    simp only [Finset.mem_biUnion,Finset.mem_univ,true_and]
    exact ⟨fun ⟨j,h⟩ => (one j i) ▸ h,fun h => ⟨i,h⟩⟩
  rw [Finset.sum_eq_single (fun _ => z)]
  · have u : Finset.univ.biUnion (fun _ : ↥ix => z) = z := union _ k
    split
    case isFalse h => exact (h u.symm).elim
    rw [Finset.prod_eq_single k]
    · intro i _ h; exact (h (one i k)).elim
    · simp
  · intro x _ ne
    have neq : z ≠ Finset.univ.biUnion x := by
      intro h
      apply ne
      funext i
      exact (union x i).symm.trans h.symm
    split
    · rename_i h; exact (neq h).elim
    · rfl
  · simp

theorem pickedBy (ps : Supply Bool) (cat : SituatedMove.catalogue v s ps = .inr [])
    (openRow : LifecycleClick.delivered s = false)
    (none : SituatedHandOver.attempts v s = ∅)
    (entriesNow : SituatedNextMove.extra v s = [item])
    (ordinary : SituatedFitRow.requests v s = oneSet)
    (rowName : SituatedSplitRow.rowId item = "initial")
    (ready : SituatedSplitRow.readyEntry s item)
    (fixed : LifecycleClick.finish s = ∅)
    (i j : options item) (both : ∀ k, k = i ∨ k = j)
    (cmp : endCost (SituatedMissionTrial.wanted s) (predictionAfter (planDist v s item) i) <
      endCost (SituatedMissionTrial.wanted s) (predictionAfter (planDist v s item) j)) :
    WholeClick.plan s v ps = .act (SituatedNextMove.extendedAction [] oneSet (items item) i) [] [] := by
  let ht : 2 ≤ 4 := by decide
  let h := SituatedMove.inHand v s ps [] cat
  let d := planDist v s item
  let g := good v s item
  have ok : g {choice item} ∅ := by
    simp [g,good,SituatedSplitRow.allowed,choice,ready]
  have ok' : g {request item} ∅ := by
    simp [g,good,SituatedSplitRow.allowed,request]
  have yes (u : options item) : g {u} ∅ := by
    rcases entries item u with rfl|rfl
    · exact ok
    · exact ok'
  have win := topChoice d s g i j
    (by simp [g,good,SituatedSplitRow.allowed]) (yes i) (yes j) both
    (fun k l => single v s item k l rowName)
    (cheaper d (idleDist _ _ _ none) s g _ _ fixed cmp)
    (ScoreOrder ht s g d (idleDist _ _ _ none) (posDist _ _ _) _)
  have w : SituatedNextMove.winners v [] s ht h = {some (SituatedNextMove.extendedAction [] oneSet (items item) i)} := by
    rw [SituatedNextMove.winners,if_neg (by simp [entriesNow])]
    unfold SituatedSplitRow.trial
    let take := fun (rs : Finset String) (ps : List (Candidate Bool)) =>
      (SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s
        (SituatedSplitRow.prediction v s [] rs ps.toFinset)
        (SituatedSplitRow.allowed v s [] rs ps.toFinset) ht)).image
          (SituatedNextMove.translate (SituatedNextMove.extendedAction [] rs ps.toFinset))
    change take (SituatedFitRow.requests v s) (SituatedNextMove.extra v s) = _
    rw [ordinary,entriesNow]
    unfold take
    rw [show [item].toFinset = items item by simp [items]]
    change (SituatedNextMove.tied s ht (SituatedFitRow.buildTrial s d g ht)).image _ = _
    rw [win,Finset.image_singleton]
    rfl
  have add : SituatedNextMove.additions v [] s ht h = {SituatedNextMove.extendedAction [] oneSet (items item) i} := by
    simp [SituatedNextMove.additions,w]
  have hit : SituatedNextMove.first (SituatedNextMove.ordered v s) (SituatedNextMove.additions v [] s ht h) =
      some (SituatedNextMove.extendedAction [] oneSet (items item) i) := by
    cases e : SituatedNextMove.first (SituatedNextMove.ordered v s) (SituatedNextMove.additions v [] s ht h) with
    | none =>
      have mem : SituatedNextMove.extendedAction [] oneSet (items item) i ∈ SituatedNextMove.ordered v s := by
        rcases entries item i with rfl|rfl
        · rw [SituatedNextMove.mem_ordered]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨_,by simp [entriesNow],rfl⟩)
        · apply SituatedNextMove.covers _ _ ((SituatedFitRow.offered _ _ _).mp (by rw [ordinary]; simp [oneSet]))
          simp
      exact (SituatedNextMove.firstMiss e mem (by simp [add])).elim
    | some a => exact congrArg some (by simpa [add] using SituatedNextMove.member e)
  rw [WholeClick.plan,SituatedMove.resolved _ _ _ _ openRow cat]
  change SituatedMove.move v s ht h = _
  simp only [SituatedMove.move,SituatedNextMove.choose,openRow,Bool.false_eq_true,if_false,hit,Option.getD_some,
    reduceCtorEq,w]
  rw [WholeClick.noTies _ _ (by simp)]
  rcases entries item i with rfl|rfl
  · cases item <;> rfl
  · rfl

theorem picked (ps : Supply Bool) (cat : SituatedMove.catalogue v s ps = .inr [])
    (openRow : LifecycleClick.delivered s = false)
    (none : SituatedHandOver.attempts v s = ∅)
    (entriesNow : SituatedNextMove.extra v s = [item])
    (ordinary : SituatedFitRow.requests v s = oneSet)
    (rowName : SituatedSplitRow.rowId item = "initial")
    (ready : SituatedSplitRow.readyEntry s item)
    (fixed : LifecycleClick.finish s = ∅)
    (wants : SituatedMissionTrial.wanted s = Finset.univ)
    (facts : s.mission.wantOf "initial" = {true,false})
    (q : SituatedSplitRow.typingChance s "initial" = 9/100)
    (cost : endCost Finset.univ (SituatedSplitRow.chanceFor v s item) < -(3/5)) :
    WholeClick.plan s v ps = .act (SituatedNextMove.splitAction item) [] [] := by
  have cmp : endCost (SituatedMissionTrial.wanted s) (predictionAfter (planDist v s item) (choice item)) <
      endCost (SituatedMissionTrial.wanted s) (predictionAfter (planDist v s item) (request item)) := by
    rw [wants,show predictionAfter (planDist v s item) (choice item) = _ from funext (choiceDist _ _ _ none)]
    exact cost.trans (requestCost _ (requestDist v s item none q facts))
  exact pickedBy v s item ps cat openRow none entriesNow ordinary rowName ready fixed
    (choice item) (request item) (entries item) cmp

/-- Tight bounds for the second click. Scale by powers of two to
use three terms of the logarithm series near one. -/
theorem logRange (x y : ℝ) (k : ℕ) (eq : (1+y)/(1-y) = x * 2^k)
    (pos : 0 < x) (small : |y| < 1) :
    |1/2 * (Real.log x + k * Real.log 2) - (y + y^3/3 + y^5/5)| ≤
      |y|^7 / (1-y^2) := by
  have h := Real.sum_range_sub_log_div_le small 3
  rw [eq,Real.log_mul pos.ne' (by positivity),Real.log_pow] at h
  norm_num [Finset.sum_range_succ] at h
  exact h

theorem lowerRequest (l r : Fct → ℝ)
    (left : ∀ z, l z = (if z = ∅ then 3/4 else 0) + (if z = {true,false} then 1/4 else 0))
    (right : ∀ z, r z = (if z = ∅ then 46943/60000 else 0) +
      (if z = {true} then 549/20000 else 0) + (if z = {false} then 489/20000 else 0) +
      (if z = {true,false} then 9943/60000 else 0)) :
    endCost Finset.univ l < endCost Finset.univ r := by
  have all : (Finset.univ : Finset Fct) = {∅,{true},{false},{true,false}} := by decide +kernel
  unfold endCost
  rw [all,Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),Finset.sum_pair (by decide +kernel)]
  simp only [left,right]
  norm_num [factWeight,factBase,show (∅ : Fct) ≠ {true,false} by decide +kernel,
    show ({true} : Fct) ≠ {true,false} by decide +kernel,show ({false} : Fct) ≠ {true,false} by decide +kernel,
    show ({true,false} : Fct) ≠ {true} by decide +kernel]
  have h0 := (abs_le.mp (logRange (3/4) (-1/7) 0 (by norm_num) (by norm_num) (by norm_num))).2
  have h1 := (abs_le.mp (logRange (1/4/9) (-1/17) 5 (by norm_num) (by norm_num) (by norm_num))).2
  have h2 := (abs_le.mp (logRange (46943/60000) (-13057/106943) 0 (by norm_num) (by norm_num) (by norm_num))).1
  have h3 := (abs_le.mp (logRange (549/20000/3) (107/1357) 7 (by norm_num) (by norm_num) (by norm_num))).1
  have h4 := (abs_le.mp (logRange (489/20000/3) (27/1277) 7 (by norm_num) (by norm_num) (by norm_num))).1
  have h5 := (abs_le.mp (logRange (9943/60000/9) (3011/36761) 6 (by norm_num) (by norm_num) (by norm_num))).1
  norm_num at h0 h1 h2 h3 h4 h5
  linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]

end
end DarkTower.WarMachine.WholeClick.SplitExample
