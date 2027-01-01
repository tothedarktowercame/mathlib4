import DarkTower.WarMachine.SituatedAllowedRecord
import DarkTower.AIF.Ambiguity
import DarkTower.AIF.Risk

/-! # States reached by positive-weight plans

At the first decision, keep the union of the supports at times 0 through T.
The prefix search carries each plan separately. A row is required only when
a plan reaches its source just before taking its action. The likelihood and
the entire outcome alphabet stay intact. The proof does not authorize learning
from a shorter table or using a later observation as if it were the initial one.
Counts for the unrestricted visible closure are calculated by phase below.
The model used for the decision keeps all outcomes.
-/
namespace DarkTower.WarMachine.SituatedReachableStates
open DarkTower.AIF PolicyRollout PolicyHorizon PolicyPrecision
open scoped Classical
noncomputable section

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (x : Trial S O U T)

def reached (s : S) :=
  ∃ p, 0 < x.gen.E.weight p ∧ ∃ n ≤ T, 0 < rolloutState x.gen.model (x.actionAt p) n s

abbrev Kept := {s // reached x s}

def used (u : U) (s : S) :=
  ∃ p, 0 < x.gen.E.weight p ∧ ∃ n < T, x.actionAt p n = u ∧
    0 < rolloutState x.gen.model (x.actionAt p) n s

/-- Only the positive edges of the specified prefix are needed. -/
def prefixSet (p : Policy U T) : ℕ → Set S
  | 0 => {s | 0 < x.gen.model.q₀ s}
  | n+1 => {z | ∃ s ∈ prefixSet p n, 0 < x.gen.model.B (x.actionAt p n) s z}

theorem prefixExact (p : Policy U T) (n : ℕ) (z : S) :
    z ∈ prefixSet x p n ↔ 0 < rolloutState x.gen.model (x.actionAt p) n z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [prefixSet, rolloutState_succ]
    constructor
    · rintro ⟨s,h,b⟩
      exact lt_of_lt_of_le (mul_pos b ((ih s).mp h)) (Finset.single_le_sum
        (fun i _ => mul_nonneg (x.gen.model.B_nonneg (x.actionAt p n) i z) (rolloutState_nonneg x.gen.model (x.actionAt p) n i))
        (Finset.mem_univ s))
    · intro h
      by_contra no
      apply (not_lt.mpr (Finset.sum_nonpos (fun s _ => not_lt.mp fun pos =>
        no ⟨s,(ih s).mpr (pos_of_mul_pos_right pos (x.gen.model.B_nonneg _ _ _)),
          pos_of_mul_pos_left pos (rolloutState_nonneg _ _ _ _)⟩))) h


theorem closure (s : S) :
    reached x s ↔ ∃ p, 0 < x.gen.E.weight p ∧ ∃ n ≤ T, s ∈ prefixSet x p n := by
  simp only [prefixExact,reached]

theorem closed {u s z} (h : used x u s) (b : 0 < x.gen.model.B u s z) : reached x z := by
  obtain ⟨p,hp,n,hn,rfl,hs⟩ := h
  exact (closure x z).mpr ⟨p,hp,n+1,hn, s,(prefixExact x p n s).mpr hs,b⟩

theorem sumKept (f : S → ℝ) (zero : ∀ s, ¬ reached x s → f s = 0) :
    ∑ s : Kept x, f s = ∑ s, f s := by
  rw [← Finset.sum_subtype (Finset.univ.filter (reached x)) (by simp) f]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun s _ h => zero s (by simpa using h)

def restrict (live : ∃ p, 0 < x.gen.E.weight p) (d : U → Kept x → Kept x → ℝ)
    (nn : ∀ u s z, 0 ≤ d u s z) (total : ∀ u s, ∑ z, d u s z = 1) :
    ForwardModel (Kept x) O U where
  A s := x.gen.model.A s
  A_nonneg s := x.gen.model.A_nonneg s
  A_colsum s := x.gen.model.A_colsum s
  q₀ s := x.gen.model.q₀ s
  q₀_nonneg s := x.gen.model.q₀_nonneg s
  q₀_sum := by
    obtain ⟨p,hp⟩ := live
    rw [sumKept x x.gen.model.q₀ (fun s h => le_antisymm (not_lt.mp fun b => h ⟨p,hp,0,by simp,b⟩)
      (x.gen.model.q₀_nonneg _)),x.gen.model.q₀_sum]
  B u s z := if used x u s then x.gen.model.B u s z else d u s z
  B_nonneg u s z := by split; exact x.gen.model.B_nonneg ..; exact nn ..
  B_rowsum u s := by
    by_cases h : used x u s
    · simp only [if_pos h]
      rw [sumKept x (x.gen.model.B u s) (fun z hz => le_antisymm (not_lt.mp fun b => hz (closed x h b))
        (x.gen.model.B_nonneg ..)),x.gen.model.B_rowsum]
    · simp [h,total]

def stay (_ : U) (s z : Kept x) : ℝ := if z = s then 1 else 0
def model (live : ∃ p, 0 < x.gen.E.weight p) :=
  restrict x live (stay x) (by intros; unfold stay; split <;> norm_num) (by intros; simp [stay])

/-- Even an arbitrary choice of the unused rows has the same rollout. -/
structure Rows (m : ForwardModel (Kept x) O U) : Prop where
  start : ∀ s, m.q₀ s = x.gen.model.q₀ s
  emit : ∀ s, m.A s = x.gen.model.A s
  step : ∀ u (s : Kept x), used x u s → ∀ z, m.B u s z = x.gen.model.B u s z

theorem rows (live) : Rows x (model x live) :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ _ h _ => if_pos h⟩

variable {x} {m : ForwardModel (Kept x) O U} (r : Rows x m)
  {p : Policy U T} (hp : 0 < x.gen.E.weight p) {n : ℕ} (hn : n ≤ T)

include hp hn in
theorem outside {s : S} (h : ¬ reached x s) :
    rolloutState x.gen.model (x.actionAt p) n s = 0 :=
  le_antisymm (not_lt.mp fun b => h ⟨p,hp,n,hn,b⟩) (rolloutState_nonneg ..)

include r hp hn in
theorem state (z : Kept x) :
    rolloutState m (x.actionAt p) n z = rolloutState x.gen.model (x.actionAt p) n z := by
  induction n generalizing z with
  | zero => exact r.start z
  | succ n ih =>
    rw [rolloutState_succ,rolloutState_succ,← sumKept x _ (fun s h => by
      rw [outside hp (Nat.le_of_succ_le hn) h,mul_zero])]
    apply Finset.sum_congr rfl
    intro s _
    rw [ih (Nat.le_of_succ_le hn)]
    by_cases b : 0 < rolloutState x.gen.model (x.actionAt p) n s
    · rw [r.step _ _ ⟨p,hp,n,hn,rfl,b⟩]
    · rw [le_antisymm (not_lt.mp b) (rolloutState_nonneg ..),mul_zero,mul_zero]

include r hp hn in
theorem outcome :
    predictedOutcome m (x.actionAt p) n = predictedOutcome x.gen.model (x.actionAt p) n := by
  funext o
  unfold predictedOutcome
  rw [← sumKept x _ (fun s h => by rw [outside hp hn h,mul_zero])]
  simp_rw [r.emit,state r hp hn]

include r hp hn in
theorem terms (C : O → ℝ) :
    stepRisk m (x.actionAt p) n C = stepRisk x.gen.model (x.actionAt p) n C ∧
    stepAmbiguity m (x.actionAt p) n = stepAmbiguity x.gen.model (x.actionAt p) n := by
  constructor
  · simp only [stepRisk,outcome r hp hn]
  · unfold stepAmbiguity rowEntropy
    rw [← sumKept x _ (fun s h => by rw [outside hp hn h,zero_mul])]
    simp_rw [r.emit,state r hp hn]

variable (x) in
def trial (m : ForwardModel (Kept x) O U) : Trial (Kept x) O U T where
  gen := ⟨m,x.gen.C,x.gen.E⟩
  betaPrior := x.betaPrior
  horizon_pos := x.horizon_pos
  novelty o s := x.novelty o s
  novelty_nonneg o s := x.novelty_nonneg o s

include r hp hn in
theorem novelty :
    (trial x m).noveltyStep m (x.actionAt p) n = x.noveltyStep x.gen.model (x.actionAt p) n := by
  unfold Trial.noveltyStep
  rw [← sumKept x _ (fun s h => by rw [outside hp hn h,zero_mul])]
  simp_rw [r.emit,state r hp hn]
  rfl

/-- At the click's initial reading the prior is already the conditional law. -/
theorem first {X : Type*} [Fintype X] [DecidableEq X] (t : Trial X O U T)
    (o : ℕ → O) (p : Policy U T)
    (law : ∀ s, t.gen.model.A s (o 0) * t.gen.model.q₀ s = t.gen.model.q₀ s) :
    t.freeEnergy o p 0 = 0 ∧ t.expectedFreeEnergy o p 0 =
      horizonEFE t.gen.model t.horizon_pos p (t.gen.C.shift 0).mass -
        ↑(∑ i : Fin T, t.noveltyStep t.gen.model (t.actionAt p) (i.val+1)) := by
  have prob : ExactBeliefTrajectory.observationProbability t.gen.model.A noTransition
      (o 0) t.gen.model.q₀ = 1 := by
    rw [ExactBeliefTrajectory.observationProbability,predictedState_noTransition]
    simp_rw [law]
    exact t.gen.model.q₀_sum
  have h : t.beliefUnder o p 0 = some (initialBeliefAsBelief t.gen.model) := by
    rw [Trial.beliefUnder]
    cases e : bayesUpdate t.gen.model noTransition noTransition_nonneg (o 0)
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
  simp only [dif_pos t.horizon_pos,planningModel_initial,Trial.noveltyFrom,DarkTower.AIF.expectedFreeEnergy]
  have eq : restOfPolicy p 0 = p := by
    funext j
    exact congrArg p (Fin.ext (Nat.zero_add _))
  rw [eq]
  rfl

variable (o : ℕ → O) (law : ∀ s, x.gen.model.A s (o 0) * x.gen.model.q₀ s = x.gen.model.q₀ s)

include r hp law in
theorem score :
    (trial x m).freeEnergy o p 0 = x.freeEnergy o p 0 ∧
    (trial x m).expectedFreeEnergy o p 0 = x.expectedFreeEnergy o p 0 := by
  have a := first x o p law
  have b := first (trial x m) o p (fun s => by
    change m.A s _ * m.q₀ s = m.q₀ s
    rw [r.emit,r.start,law])
  refine ⟨b.1.trans a.1.symm, ?_⟩
  rw [a.2,b.2]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have h := terms r hp i.isLt ((x.gen.C.shift 0).mass (i.val+1))
    exact congrArg₂ (· + ·) h.1 (congrArg (fun z : ℝ => (z : EReal)) h.2)
  · exact congrArg (fun z : ℝ => (z : EReal)) (Finset.sum_congr rfl fun i _ => novelty r hp i.isLt)

variable [Fintype U] [DecidableEq U]

omit [DecidableEq U] in
include r law in
theorem weights (β : PolicyTemperature) (prior : Bool) :
    extendedPolicyPosterior β (trial x m).gen.E
      (fun p => if prior then 0 else (trial x m).freeEnergy o p 0)
      (fun p => (trial x m).expectedFreeEnergy o p 0) =
    extendedPolicyPosterior β x.gen.E (fun p => if prior then 0 else x.freeEnergy o p 0)
      (fun p => x.expectedFreeEnergy o p 0) := by
  unfold extendedPolicyPosterior
  have h (p) : extendedPolicyWeight β (trial x m).gen.E
      (fun p => if prior then 0 else (trial x m).freeEnergy o p 0)
      (fun p => (trial x m).expectedFreeEnergy o p 0) p =
    extendedPolicyWeight β x.gen.E (fun p => if prior then 0 else x.freeEnergy o p 0)
      (fun p => x.expectedFreeEnergy o p 0) p := by
    unfold extendedPolicyWeight
    change ENNReal.ofReal (x.gen.E.weight p) * _ = _
    by_cases pos : 0 < x.gen.E.weight p
    · simp only [(score r pos o law).1,(score r pos o law).2]
    · simp [le_antisymm (not_lt.mp pos) (x.gen.E.nonneg p)]
  funext p
  simp_rw [h]

include r law in
theorem decision (β : PolicyTemperature) :
    (trial x m).policyPrior o β 0 = x.policyPrior o β 0 ∧
    (trial x m).policyPosterior o β 0 = x.policyPosterior o β 0 ∧
    (trial x m).actionMass o β 0 x.horizon_pos = x.actionMass o β 0 x.horizon_pos := by
  have post : (trial x m).policyPosterior o β 0 = x.policyPosterior o β 0 := weights r o law β false
  exact ⟨weights r o law β true,post,by unfold Trial.actionMass; rw [post]⟩


section Click
local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩
open CascadeBuild SituatedAllowedPlans SituatedSmallState SituatedAllowedRecord
open LifecycleClick (Action ViewOn SavedOn delivered finish)
open LifecycleFirstFit (Catalogue)
open SituatedFitRow (Entry InHand requests)
open SituatedNoReturn (seen)
variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  (s : SavedOn V) (ht : 2 ≤ T) (c : ViewOn V) (fits : Catalogue V)
  (q : EndPrediction V A Empty) (t : Full V A T)

def shortTies (live : ∃ p, 0 < t.gen.E.weight p) :=
  letI : DecidableEq (Kept (reduced (finish s) q t)) := Subtype.instDecidableEq
  let u := trial (reduced (finish s) q t) (model _ live)
  Finset.univ.filter (selects u (seen (finish s)) t.betaPrior 0 t.horizon_pos)

set_option maxHeartbeats 800000 in
theorem tiedEq (live : ∃ p, 0 < t.gen.E.weight p) :
    shortTies s q t live = bothTies s q t := by
  have h := decision (rows (reduced (finish s) q t) live) (seen (finish s)) (smallLaw _ q) t.betaPrior
  unfold shortTies bothTies selects
  dsimp only
  simp only [massEq,h.2.2]


theorem handLive {I : Type} [DecidableEq I] (good : Finset I → Finset Empty → Prop)
    (h : good ∅ ∅) (ht : 2 ≤ T) :
    ∃ p, 0 < (buildHabit (T := T) good (Habit.uniform _)).weight p := by
  obtain ⟨p,hp,_⟩ := exists_allowable_built (T := T) (good := good) ∅ ∅ h (by simp; omega)
  exact ⟨p,by simp [buildHabit,hp,Habit.uniform]⟩

def winners :=
  let rs := requests c s
  let ps := (SituatedNextMove.extra c s).toFinset
  if SituatedNextMove.extra c s ≠ [] then
    (shortTies s (SituatedSplitRow.prediction c s fits rs ps)
      (SituatedFitRow.buildTrial s (SituatedSplitRow.prediction c s fits rs ps)
        (SituatedSplitRow.allowed c s fits rs ps) ht)
      (handLive _ (by simp [SituatedSplitRow.allowed]) ht)).image
      (SituatedNextMove.translate (SituatedNextMove.extendedAction fits rs ps))
  else if rs = ∅ then
    (shortTies s (SituatedHandOver.forecast c fits s)
      (SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht)
      (handLive _ (by simp [SituatedMissionTrial.allowed]) ht)).image
        (SituatedNextMove.translate (SituatedNextMove.typing fits))
  else
    (shortTies s (SituatedFitRow.prediction c fits s rs)
      (SituatedFitRow.expanded c fits s rs ht)
      (handLive _ (by simp [SituatedFitRow.allowed]) ht)).image
        (SituatedNextMove.translate (Sum.elim (SituatedNextMove.typing fits) (fun i => .fitRow i.val)))

def choose :=
  if delivered s then Action.done else
    (SituatedNextMove.first (SituatedNextMove.ordered c s)
      ((winners s ht c fits).biUnion fun u => match u with | none => ∅ | some a => {a})).getD
      (SituatedNextMove.handOver c s)

set_option maxHeartbeats 800000 in
theorem choice (hand : InHand c fits s) :
    choose s ht c fits = SituatedNextMove.choose c fits s ht hand := by
  rw [← bothChoice s ht c fits hand]
  simp only [choose,winners,tiedEq,bothChoose,bothWinners]
  rfl

end Click
section Prices
variable (D C : O → ℝ) (Z : ℝ)

omit [DecidableEq O] in
/-- D is a predicted outcome law, extended by zero off the kept alphabet.
Z is the old preference mass of the kept alphabet. Divide the old prices
by Z there. The change in risk is log Z, also for a nonuniform preference.
This and totalShift are arithmetic only. They do not prove QPreference for
a renormalised record or that the click uses that preference. -/
theorem shift (sum : ∑ i, D i = 1) (nn : ∀ i, 0 ≤ D i)
    (pos : ∀ i, 0 < C i) (z : 0 < Z) :
    ∑ i, D i * Real.log (D i / (C i / Z)) =
    ∑ i, D i * Real.log (D i / C i) + Real.log Z := by
  calc
    _ = ∑ i, (D i * Real.log (D i / C i) + D i * Real.log Z) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases (nn i).eq_or_lt with h|h
      · simp [← h]
      rw [div_div_eq_mul_div, mul_div_right_comm,
        Real.log_mul (div_pos h (pos i)).ne' z.ne',mul_add]
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,sum,one_mul]

theorem totalShift (g Z : ℕ → ℝ) :
    ∑ i : Fin T, (g (i.val+1) + Real.log (Z (i.val+1))) =
      ∑ i : Fin T, g (i.val+1) + ∑ i : Fin T, Real.log (Z (i.val+1)) :=
  Finset.sum_add_distrib

end Prices

section Counts
/-- Calculated by phase. Each k-set contributes 2k building states (last square and bit),
then one just-handed and one done state per distinct possible finish.
This counts the visible closure with the small bit, starting with no facts,
no other attempts, nonempty yields and both success and failure possible.
For disjoint yields there are 2^k finishes. For identical yields there
are two when k > 0. The start contributes one more. -/
def fullEqual (n : ℕ) := 1 + n * 2^n + 2 * (2 * 2^n - 1)
def fullDistinct (n : ℕ) := 1 + n * 2^n + 2 * 3^n
def oneHole (n : ℕ) := 1 + 2*n + 2*(1+2*n)
def separate (n T : ℕ) :=
  1 + ∑ k ∈ Finset.range T, n.choose k * (2*k + 2*2^k)

section One
open CascadeBuild SituatedAllowedPlans

def single (n : ℕ) (s : Finset (Fin n)) (_ : Finset Empty) := s.card ≤ 1

/-- The order table for one row, with all entries eligible. Padding each
order with hand-overs gives the support by exactList. -/
theorem oneOrder (n : ℕ) {T : ℕ} (ht : 2 ≤ T) :
    orders (single n) T = insert [] (Finset.univ.image fun i => [i]) := by
  ext xs
  rw [listed]
  constructor
  · rintro ⟨nd,_,h⟩
    change xs.toFinset.card ≤ 1 at h
    rw [List.toFinset_card_of_nodup nd] at h
    cases xs with
    | nil => simp
    | cons i l =>
      cases l with
      | nil => simp
      | cons j l => simp at h
  · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    rintro (rfl|⟨i,rfl⟩) <;> simp [single] <;> omega

theorem eight : (orders (single 7) 4).card = 8 := by
  rw [oneOrder 7 (by decide), Finset.card_insert_of_notMem (by simp)]
  rw [Finset.card_image_of_injective _ (fun i j h => by simpa using h)]
  simp

/-- In the single-row example all six tags of a singleton are reached:
two draws while building and two finishes in each subsequent phase.
Handing over immediately has the three empty-build tags. -/
abbrev OneState (n : ℕ) := Fin 3 ⊕ Fin n × (Bool ⊕ Bool × Bool)

theorem oneCount (n : ℕ) : Fintype.card (OneState n) = oneHole n := by
  simp [OneState,oneHole]
  ring

end One

section Exact
open CascadeBuild SituatedSmallState
open SituatedNoReturn (add hand)

local instance : Fintype LifecycleHole.TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (y : Fin n → Finset V)
abbrev Square (n : ℕ) := Partial (Fin n) Empty
def prediction :=
  SituatedHandOver.predict ∅ (fun _ => ∅) (fun _ => 0) y
    (fun _ => SituatedHandOver.added) (by intro; norm_num)
    (by intro; rw [SituatedHandOver.added,SituatedTypingChoice.Forecast.fresh]; norm_num)

def exampleTrial : Trial (Small V (Fin n)) (Out V (Fin n)) (Move (Fin n) Empty) 4 where
  gen := ⟨small ∅ (prediction y), SituatedTypingChoice.preference ∅,
    buildHabit (single n) (Habit.uniform _)⟩
  betaPrior := SituatedMissionTrial.Provisional.temperature
  horizon_pos := by decide

theorem plans (p : Policy (Move (Fin n) Empty) 4) :
    0 < (exampleTrial y).gen.E.weight p ↔ p = hand ∨ ∃ i, p = add i := by
  change 0 < (buildHabit (single n) (Habit.uniform _)).weight p ↔ _
  rw [show (0 < (buildHabit (single n) (Habit.uniform _)).weight p) ↔
      Allowable (single n) p by by_cases h : Allowable (single n) p <;> simp [buildHabit,Habit.uniform,h]]
  constructor
  · intro h
    obtain ⟨xs,nd,_,ok,eq⟩ := (SituatedAllowedPlans.form _ p).mp h
    change xs.toFinset.card ≤ 1 at ok
    rw [List.toFinset_card_of_nodup nd] at ok
    cases xs with
    | nil => exact .inl (List.ofFn_injective (by rw [eq]; rfl))
    | cons i l =>
      cases l with
      | nil => exact .inr ⟨i,List.ofFn_injective (by rw [eq]; rfl)⟩
      | cons j l => simp at ok
  · rintro (rfl|⟨i,rfl⟩)
    · exact (SituatedAllowedPlans.form _ _).mpr ⟨[],by simp,by simp,by simp [single],rfl⟩
    · exact (SituatedNoReturn.supported (by decide) (single n) (by simp [single]) i (by simp [single])).2

def emptyState (ph : Phase) : Small V (Fin n) := (∅,∅,⟨∅,∅,ph,none⟩,false)
def buildState (i : Fin n) (b : Bool) : Small V (Fin n) :=
  (∅,∅,⟨{i},∅,.building,some i⟩,b)
def sentState (i : Fin n) (f : Finset V) : Small V (Fin n) :=
  (∅,f,⟨{i},∅,.justHanded,none⟩,false)
def doneState (i : Fin n) (f : Finset V) : Small V (Fin n) :=
  (f,f,⟨{i},∅,.done,none⟩,false)

theorem initSupport (p) (s) :
    s ∈ prefixSet (exampleTrial y) p 0 ↔ s = emptyState .building := by
  rcases s with ⟨a,b,c,d⟩
  change 0 < (if a = ∅ ∧ b = ∅ ∧ c = start then draw c d else 0) ↔ _
  split <;> rename_i h
  · obtain ⟨rfl,rfl,rfl⟩ := h
    cases d <;> simp [draw,emptyState,start]
  · simp [emptyState, show start = (⟨∅,∅,.building,none⟩ : Square n) from rfl] at h ⊢
    tauto

theorem edge (p) (k) (s) :
    s ∈ prefixSet (exampleTrial y) p (k+1) ↔
    ∃ z ∈ prefixSet (exampleTrial y) p k, s.1 = z.2.1 ∧
      s.2.2.1 = step ((exampleTrial y).actionAt p k) z.2.2.1 ∧
      0 < (prediction y).mass (step ((exampleTrial y).actionAt p k) z.2.2.1) z.2.1 s.2.1 ∧
      0 < draw (step ((exampleTrial y).actionAt p k) z.2.2.1) s.2.2.2 := by
  rw [prefixSet]
  simp only [Set.mem_setOf_eq]
  change (∃ z ∈ prefixSet (exampleTrial y) p k, 0 < (if s.1 = z.2.1 ∧ s.2.2.1 = step ((exampleTrial y).actionAt p k) z.2.2.1 then
    (prediction y).mass s.2.2.1 s.1 s.2.1 * draw s.2.2.1 s.2.2.2 else 0)) ↔ _
  apply exists_congr
  intro z
  refine and_congr_right fun _ => ?_
  split_ifs with h
  · simp only [h.1,h.2,true_and]
    exact ⟨fun pos => ⟨pos_of_mul_pos_left pos (SituatedSmallState.nonneg ..),
      pos_of_mul_pos_right pos ((prediction y).nonneg ..)⟩,fun h => mul_pos h.1 h.2⟩
  · simp only [lt_self_iff_false, false_iff]
    exact fun a => h ⟨a.1,a.2.1⟩

theorem sentMass (i : Fin n) (f : Finset V) :
    0 < (prediction y).mass ⟨{i},∅,.justHanded,none⟩ ∅ f ↔ f = ∅ ∨ f = y i := by
  simp [prediction,SituatedHandOver.predict,SituatedHandOver.units,SituatedHandOver.one,
    SituatedTypingChoice.Forecast.mix,SituatedHandOver.added,SituatedTypingChoice.Forecast.chance,
    SituatedTypingChoice.Forecast.adequateValue,SituatedTypingChoice.Forecast.passing,
    LifecycleFirstStep.Defaults.provisional]
  split_ifs <;> norm_num <;> tauto

theorem quiet (p : Square n) (h : p.phase ≠ .justHanded ∨ p.squares = ∅)
    (s f : Finset V) :
    0 < (prediction y).mass p s f ↔ f = s := by
  rcases h with h|h <;> simp [prediction,SituatedHandOver.predict,h,
    SituatedHandOver.mass,SituatedHandOver.units,SituatedHandOver.weight] <;> split_ifs <;> simp_all

theorem handPath (k : ℕ) (s : Small V (Fin n)) :
    s ∈ prefixSet (exampleTrial y) hand k ↔
      s = emptyState (if k = 0 then .building else if k = 1 then .justHanded else .done) := by
  induction k generalizing s with
  | zero => exact initSupport y _ _
  | succ k ih =>
    rw [edge]
    have a : (exampleTrial y).actionAt hand k = .handOver := by simp [Trial.actionAt,policySeq,hand]
    simp only [ih,exists_eq_left,a]
    rcases s with ⟨x,f,p,b⟩
    cases k with
    | zero => cases b <;> simp [emptyState,step,quiet y ⟨∅,∅,.justHanded,none⟩ (.inr rfl),draw]; tauto
    | succ k =>
      cases k <;> cases b <;> simp [emptyState,step,quiet y ⟨∅,∅,.done,none⟩ (.inl (by simp)),draw] <;> tauto

theorem addedPath (i : Fin n) (k : ℕ) (s : Small V (Fin n)) :
    s ∈ prefixSet (exampleTrial y) (add i) k ↔
    if k = 0 then s = emptyState .building
    else if k = 1 then ∃ b, s = buildState i b
    else ∃ f, (f = ∅ ∨ f = y i) ∧ s = (if k = 2 then sentState i f else doneState i f) := by
  induction k generalizing s with
  | zero => exact initSupport y _ _
  | succ k ih =>
    rw [edge]
    have a : (exampleTrial y).actionAt (add i) k = if k = 0 then .addSquare i else .handOver := by
      simp [Trial.actionAt,policySeq,add,show 4 - 1 ≠ 0 by decide]
      split_ifs <;> simp_all
    simp only [ih,a]
    rcases s with ⟨x,f,p,b⟩
    cases k with
    | zero =>
      simp [emptyState,buildState,step,draw,fair,quiet y ⟨{i},∅,.building,some i⟩ (.inl (by simp))]; tauto
    | succ k =>
      cases k with
      | zero =>
        cases b <;> simp [buildState,sentState,step,draw,sentMass]; tauto
      | succ k =>
        cases k <;> cases b <;> simp [sentState,doneState,step,draw,
          quiet y ⟨{i},∅,.done,none⟩ (.inl (by simp))] <;> tauto

def label : OneState n → Small V (Fin n)
  | .inl j => emptyState (![.building,.justHanded,.done] j)
  | .inr (i,.inl b) => buildState i b
  | .inr (i,.inr (false,b)) => sentState i (if b then y i else ∅)
  | .inr (i,.inr (true,b)) => doneState i (if b then y i else ∅)

theorem labels (s : Small V (Fin n)) :
    reached (exampleTrial y) s ↔ ∃ a, label y a = s := by
  rw [closure]
  constructor
  · rintro ⟨p,hp,k,hk,h⟩
    rcases (plans y p).mp hp with rfl|⟨i,rfl⟩
    · rw [handPath] at h
      by_cases a : k = 0
      · exact ⟨.inl 0,by simp [label,h,a]⟩
      by_cases b : k = 1
      · exact ⟨.inl 1,by simp [label,h,b]⟩
      exact ⟨.inl 2,by simp [label,h,a,b]⟩
    · rw [addedPath] at h
      split at h
      · exact ⟨.inl 0,h.symm⟩
      split at h
      · obtain ⟨b,rfl⟩ := h
        exact ⟨.inr (i,.inl b),rfl⟩
      obtain ⟨f,hf,rfl⟩ := h
      rcases hf with rfl|rfl <;> split
      · exact ⟨.inr (i,.inr (false,false)),rfl⟩
      · exact ⟨.inr (i,.inr (true,false)),rfl⟩
      · exact ⟨.inr (i,.inr (false,true)),rfl⟩
      · exact ⟨.inr (i,.inr (true,true)),rfl⟩
  · rintro ⟨j|⟨i,b|⟨d,b⟩⟩,rfl⟩
    · refine ⟨hand,(plans y _).mpr (.inl rfl),j.val,by omega,?_⟩
      rw [handPath]
      fin_cases j <;> rfl
    · exact ⟨add i,(plans y _).mpr (.inr ⟨i,rfl⟩),1,by decide,
        (addedPath y _ _ _).mpr (by simp [label])⟩
    · refine ⟨add i,(plans y _).mpr (.inr ⟨i,rfl⟩),if d then 3 else 2,by split <;> decide,?_⟩
      rw [addedPath]
      cases d <;> cases b <;> simp [label]

omit [Fintype V] [DecidableEq V] in
theorem distinctLabels (ne : ∀ i, y i ≠ ∅) : Function.Injective (label y) := by
  rintro (j|⟨i,b|⟨d,b⟩⟩) (k|⟨l,c|⟨e,c⟩⟩)
  all_goals try fin_cases j
  all_goals try fin_cases k
  all_goals try cases d
  all_goals try cases e
  all_goals simp [label,emptyState,buildState,sentState,doneState]
  all_goals cases b <;> cases c <;> simp [ne,Ne.symm (ne _)]

theorem exactCount (ne : ∀ i, y i ≠ ∅) :
    Fintype.card (Kept (exampleTrial y)) = oneHole n := by
  let f : OneState n → Kept (exampleTrial y) := fun j => ⟨label y j,(labels y _).mpr ⟨j,rfl⟩⟩
  have inj : Function.Injective f := fun _ _ h => distinctLabels y ne (congrArg Subtype.val h)
  have sur : Function.Surjective f := by
    rintro ⟨s,h⟩
    obtain ⟨j,rfl⟩ := (labels y s).mp h
    exact ⟨j,rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩),oneCount]

theorem sevenKept :
    Fintype.card (Kept (exampleTrial (fun _ : Fin 7 => ({()} : Finset Unit)))) = 45 ∧
    Fintype.card (Kept (exampleTrial (fun i : Fin 7 => ({i} : Finset (Fin 7))))) = 45 := by
  constructor <;> rw [exactCount _ (by simp)] <;> rfl

end Exact

theorem seven :
    [1,2,3,4,5,6,7].map fullEqual = [9,23,55,127,287,639,1407] ∧
    fullDistinct 7 = 5271 ∧ oneHole 7 = 45 ∧ separate 7 4 = 1067 := by
  norm_num [fullEqual,fullDistinct,oneHole,separate,Finset.sum_range_succ,Nat.choose]

/-- Calculated case. If just one of the seven fits covers the outstanding goal, the other
six have empty credit. A subset has two finishes exactly when it contains
that fit. On the allowed paths it is the only singleton with two finishes. -/
theorem oneCover :
    1 + 7 * 2^7 + 2 * (2^7 + 2^6) = 1281 ∧
    1 + 2*7 + 2*(1+7+1) = 33 := by decide

theorem growth (n : ℕ) : oneHole n = 6*n + 3 := by unfold oneHole; omega

theorem many (n T : ℕ) (h : n < T) : 2^n ≤ separate n T := by
  have b := Finset.single_le_sum (f := fun k => n.choose k * (2*k + 2*2^k))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
  rw [Nat.choose_self,one_mul] at b
  unfold separate
  omega

/-- A tag for the start, or a chosen set with the last entry and bit,
or a chosen set with a successful subset and the hand-over phase. A
singleton policy has only tags for the empty set and singletons. -/
abbrev Tag (n : ℕ) := Option (Finset (Fin n) ×
  ((Fin n × Bool) ⊕ (Finset (Fin n) × Bool)))

def tags {n : ℕ} (a : Finset (Fin n)) : Finset (Tag n) :=
  ((a ×ˢ Finset.univ).image fun t => some (a,.inl t)) ∪
  ((a.powerset ×ˢ Finset.univ).image fun t => some (a,.inr t))

def codes (n T : ℕ) :=
  insert none ((Finset.range T).biUnion fun k =>
    (Finset.univ.powersetCard k).biUnion (tags (n := n)))

theorem tagBound {n : ℕ} (a : Finset (Fin n)) :
    (tags a).card ≤ 2*a.card + 2*2^a.card := by
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · exact Finset.card_image_le.trans (by simp [mul_comm])
  · exact Finset.card_image_le.trans (by simp [mul_comm])

theorem bound (n T : ℕ) :
    (codes n T).card ≤ separate n T := by
  unfold codes separate
  rw [add_comm 1]
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro k _
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (2*k + 2*2^k) := by
      apply Finset.sum_le_sum
      intro a ha
      simpa [(Finset.mem_powersetCard.mp ha).2] using tagBound a
    _ = _ := by simp

omit [Fintype U] [DecidableEq U] in
/-- The bound applies to the actual restriction when its states are
distinguished by the tags. A fixed start and deterministic union by
successful subset suffice, with no background attempts. -/
theorem counted (n : ℕ) (f : Kept x → ↥(codes n T)) (h : Function.Injective f) :
    Fintype.card (Kept x) ≤ separate n T :=
  (Fintype.card_le_of_injective f h).trans (by simpa using bound n T)

end Counts
/-- With a fixed horizon, this bound is polynomial in the fit count. -/
theorem polynomial (n T : ℕ) :
    separate n T ≤ 1 + T * ((n+1)^(T-1) * (2*T + 2*2^T)) := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _k ∈ Finset.range T, (n+1)^(T-1) * (2*T + 2*2^T) := by
      apply Finset.sum_le_sum
      intro k hk
      have h := Finset.mem_range.mp hk
      exact Nat.mul_le_mul ((Nat.choose_le_pow n k).trans
        ((Nat.pow_le_pow_left (Nat.le_succ n) k).trans
          (Nat.pow_le_pow_right (by omega) (by omega))))
        (Nat.add_le_add (Nat.mul_le_mul_left _ h.le)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h.le)))
    _ = _ := by simp

/-- Two states, one move. The other state is positively reached at step one.
Sending its mass back to the start changes the one-step G. -/
def exampleModel (half : Bool) : ForwardModel Bool Bool Unit where
  q₀ s := if s then 0 else 1
  q₀_nonneg s := by cases s <;> norm_num
  q₀_sum := by simp
  A s o := if s = o then 1 else 0
  A_nonneg s o := by split <;> norm_num
  A_colsum s := by simp
  B _ _ z := if half then 1/2 else if z then 0 else 1
  B_nonneg _ _ z := by cases half <;> cases z <;> norm_num
  B_rowsum _ _ := by cases half <;> norm_num

theorem lost :
    0 < rolloutState (exampleModel true) (fun _ => ()) 1 true ∧
    horizonEFE (exampleModel true) (by decide : 0 < 1) (fun _ => ()) (fun _ _ => 1/2) ≠
    horizonEFE (exampleModel false) (by decide : 0 < 1) (fun _ => ()) (fun _ _ => 1/2) := by
  norm_num [horizonEFE,stepTerm,stepRisk,stepAmbiguity,rowEntropy,predictedOutcome,rolloutState,
    exampleModel, Fin.sum_univ_one]
  exact (EReal.coe_pos.mpr (Real.log_pos (by norm_num : (1:ℝ) < 2))).ne

end
end DarkTower.WarMachine.SituatedReachableStates
