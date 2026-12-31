import DarkTower.WarMachine.LifecycleHoleAttemptModel
import DarkTower.WarMachine.SituatedReturnDominance
import DarkTower.AIF.HabitSupport
namespace DarkTower.WarMachine.LifecycleHoleChoice
open DarkTower.AIF PolicyPrecision PolicyRollout PolicyHorizon
open LifecycleHoleAttemptModel LifecycleHoleCandidates LifecycleHoleCandidates.Examples Index
open LifecycleTurnModel (SliceObservation)
noncomputable section
abbrev O := SliceObservation
abbrev U := Option Bool
def unit (u : U) : Finset Index := u.elim ∅ (fun v => if v then {four} else {nine})
def claims (a b : Claim) (h : String) := if h = "A4" then a else b
def forecast (a b : Claim) (u : U) := u.elim returning (fun v => if v then attempt "A4" a else attempt "A9" b)
def handed (r : ℝ) (hr : 0 ≤ r) : Handed Index :=
  ⟨fun p => if p 0 = {nine} then r else if p 0 = {four} ∨ p 0 = ∅ then 1 else 0, fun _ => by split_ifs <;> linarith⟩
def equal : Handed Index := handed 1 one_pos.le
theorem sourced (k : String) (a b : Claim) (E : Handed Index) (u : U) (pos : 0 < E.weight (fun _ => unit u)) :
    model (post k) (pin k) E (claims a b) (unit u) = some (forecast a b u) := by
  cases u with
  | none => exact empty _
  | some v =>
    cases v
    · exact singleton _ (Or.inr ⟨pos, nine, rfl, _, (targets k).2⟩)
    · exact singleton _ (Or.inr ⟨pos, four, rfl, _, (targets k).1⟩)
def pref (o : O) := provisionalPreference o / ∑ x, provisionalPreference x

theorem totalWeight : ∑ x : O, provisionalPreference x = 33/2 := by
  rw [Fintype.sum_prod_type, show (Finset.univ : Finset (Option LifecycleTurn.ObservationValue)) =
    {none, some .passingWitness, some .recordedMismatch} by decide,
    show (Finset.univ : Finset LifecycleTurn.CostBucket) = {.low, .medium, .high, .overBudget} by decide]
  simp [Finset.sum_insert, provisionalPreference, passWeight, failedWeight, expensiveFactor]
  norm_num

theorem pref_eq (o : O) : pref o = provisionalPreference o / (33/2) := by
  unfold pref
  rw [totalWeight]

theorem prefSum : ∑ o, pref o = 1 := by
  unfold pref
  rw [← Finset.sum_div, totalWeight]
  norm_num

theorem prefPos (o : O) : 0 < pref o := by
  unfold pref
  rw [totalWeight]
  exact div_pos (positive o) (by norm_num)

def risk (m : AttemptModel) := ∑ o, m.predicted.p o * Real.log (m.predicted.p o / pref o)
def score (m : Option AttemptModel) := m.map risk
def weight (β : PolicyTemperature) (E : Handed Index) (u : Finset Index) (m : Option AttemptModel) :=
  (score m).map fun g => extendedPolicyWeight β E (fun _ => 0) (fun _ => ↑g) (fun _ => u)
theorem refused (β : PolicyTemperature) (E : Handed Index) (u : Finset Index) (m : Option AttemptModel)
    (h : m = none) : score m = none ∧ weight β E u m = none := by rw [h]; exact ⟨rfl, rfl⟩
variable (a b : Claim) (E : Handed Index) (β : PolicyTemperature)
def trial : Trial O O U 1 where
  gen := ⟨⟨fun u _ => (forecast a b u).predicted.p, fun u _ => (forecast a b u).predicted.nonneg,
    fun u _ => (forecast a b u).predicted.sum_one, fun x o => if o = x then 1 else 0,
    fun _ _ => ite_nonneg zero_le_one le_rfl, fun _ => by simp, returning.predicted.p,
    returning.predicted.nonneg, returning.predicted.sum_one⟩,
    Preference.constant pref (fun o => (prefPos o).le),
    ⟨fun p => E.weight (fun _ => unit (p 0)), fun _ => E.nonneg _⟩⟩
  betaPrior := β
  horizon_pos := Nat.one_pos
  novelty := fun _ _ => 0
  novelty_nonneg := fun _ _ => le_rfl
def bel := (trial a b E β).softBeliefUnder (fun _ (_ : Unit) => 1) (fun _ _ => zero_le_one) (fun _ _ => 1)
def free := (trial a b E β).softFreeEnergy (fun _ (_ : Unit) => 1) (fun _ _ => zero_le_one) (fun _ _ => 1)
theorem seen (p : Policy U 1) : (bel a b E β p 0).isSome :=
  (trial a b E β).softBeliefUnder_isSome_of_pos _ _ _ (fun _ _ => one_pos) p 0
theorem freeZero (p : Policy U 1) : free a b E β p 0 = 0 := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (seen a b E β p)
  unfold free
  change (trial a b E β).softStepFreeEnergy _ _ _ p 0 = 0
  rw [(trial a b E β).softStepFreeEnergy_zero _ _ _ p hs, predictedState_noTransition]
  simp [softEvidence, softLikelihood, initialBeliefAsBelief, trial, returning.predicted.sum_one]
theorem exactG (p : Policy U 1) :
    (trial a b E β).gFrom (bel a b E β) p 0 = ↑(risk (forecast a b (p 0))) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (seen a b E β p)
  let M := planningModel (trial a b E β).gen.model s
  let σ := policySeq (Nat.sub_pos_of_lt (show 0 < 1 from Nat.one_pos)) (restOfPolicy p 0)
  have r (x) : rolloutState M σ 1 x = (forecast a b (p 0)).predicted.p x := by
    change (∑ y, (forecast a b (p 0)).predicted.p x * s.p y) = _
    rw [← Finset.mul_sum, s.sum_one, mul_one]
  have h (o) : predictedOutcome M σ 1 o = (forecast a b (p 0)).predicted.p o := by
    simp only [predictedOutcome, r]; simp [M, trial]
  simp only [Trial.gFrom, hs, dif_pos Nat.one_pos, expectedFreeEnergy, horizonEFE_one,
    Trial.noveltyFrom, Nat.sub_zero, Fin.sum_univ_one]
  change stepTerm M σ 1 ((trial a b E β).gen.C.shift 0).mass - ↑((trial a b E β).noveltyStep M σ 1) = _
  unfold stepTerm stepRisk
  rw [if_neg (fun ⟨o, _, ho⟩ => (prefPos o).ne' ho)]
  simp only [h]
  simp [stepAmbiguity, rowEntropy, Trial.noveltyStep, M, trial, Preference.shift, risk]
  apply Finset.sum_congr rfl
  intro o _
  split
  · rfl
  · rw [le_antisymm (not_lt.mp ‹_›) ((forecast a b (p 0)).predicted.nonneg o), zero_mul]
def G (q : ℝ) := q * Real.log (q / (8/33)) + (1-q) * Real.log ((1-q) / (1/66))
theorem attemptG (h : String) (q : Claim) : risk (attempt h q) = G q.val := by
  simp only [risk, attempt, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp [G, pref_eq, provisionalPreference, passWeight, failedWeight, expensiveFactor, show LifecycleTurn.CostBucket.high ≠ .low by decide]
  norm_num [div_eq_mul_inv]
theorem returnG : risk returning = Real.log (33/2) := by
  simp [risk, returning, pref_eq, provisionalPreference, passWeight, failedWeight, expensiveFactor]
theorem order : G (3/4) < G (1/4) := by
  norm_num [G]
  rw [show (99:ℝ)/2 = (99/32)*16 by norm_num, show (33:ℝ)/2 = (33/32)*16 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_pos (by norm_num : (1:ℝ) < 16)]

theorem beatsReturn : G (3/4) < Real.log (33/2) := by
  norm_num [G]
  linarith [Real.log_lt_log (by norm_num : (0:ℝ) < 99/32) (by norm_num : (99:ℝ)/32 < 33/2)]

def mass := (trial a b E β).actionMassFrom (bel a b E β) (free a b E β) β 0 Nat.one_pos
def picks := (trial a b E β).SelectsFrom (bel a b E β) (free a b E β) β 0 Nat.one_pos
theorem excluded (u : U) (hz : E.weight (fun _ => unit u) = 0) : mass a b E β u = 0 := by
  rw [mass, SituatedReturnDominance.actionMassFrom_zero_eq_posterior]
  exact Trial.posteriorFrom_eq_zero_of_habit_zero _ _ _ _ _ _ hz
def W (u : U) := E.weight (fun _ => unit u) * Real.exp (-(policyPrecision β * risk (forecast a b u)))
theorem pick (u : U) (h : ∀ v, W a b E β v ≤ W a b E β u) : picks a b E β u := by
  intro v
  rw [SituatedReturnDominance.actionMassFrom_zero_eq_posterior, SituatedReturnDominance.actionMassFrom_zero_eq_posterior]
  apply ENNReal.div_le_div_right
  simp only [extendedPolicyWeight, freeZero, exactG, sub_zero, ← EReal.coe_mul, ← EReal.coe_neg,
    EReal.exp_coe, ← ENNReal.ofReal_mul ((trial a b E β).gen.E.nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h v)
theorem compare (u : U) (h : ∀ v, risk (forecast a b u) ≤ risk (forecast a b v)) :
    picks a b equal β u := by
  apply pick; intro v
  have hw (x : U) : equal.weight (fun _ => unit x) = 1 := by cases x with | none => rfl | some y => cases y <;> rfl
  simp only [W, hw, one_mul, Real.exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (h v) (policyPrecision_pos β).le)
def high : Claim := ⟨3/4, by norm_num⟩
def low : Claim := ⟨1/4, by norm_num⟩
theorem scores : risk (forecast high low (some true)) = G (3/4) ∧
    risk (forecast high low (some false)) = G (1/4) ∧ risk (forecast high low none) = Real.log (33/2) :=
  ⟨by simpa [high, forecast] using attemptG "A4" high, by simpa [low, forecast] using attemptG "A9" low, returnG⟩
theorem chosen : picks high low equal β (some true) := by
  apply compare
  rintro (_|(_|_)) <;> simp [forecast, attemptG, returnG, high, low]
  · exact beatsReturn.le
  · simpa using order.le
theorem swapped : picks low high equal β (some false) := by
  apply compare
  rintro (_|(_|_)) <;> simp [forecast, attemptG, returnG, high, low]
  · exact beatsReturn.le
  · simpa using order.le
theorem tied (v : Bool) : picks high high equal β (some v) := by
  apply compare
  rintro (_|(_|_)) <;> cases v <;> simp [forecast, attemptG, returnG, high]
  all_goals exact beatsReturn.le
theorem atZero : Real.log (33/2) < G 0 := by
  norm_num [G]
  exact Real.log_lt_log (by norm_num) (by norm_num)
def ratio := Real.exp (G (1/4) - G (3/4)) + 1
theorem biased : picks high low (handed ratio (by unfold ratio; positivity)) ⟨1, one_pos⟩ (some false) := by
  apply pick
  have h : Real.exp (-G (3/4)) < ratio * Real.exp (-G (1/4)) := by
    rw [ratio, add_mul, ← Real.exp_add, show G (1/4) - G (3/4) + -G (1/4) = -G (3/4) by ring]
    exact lt_add_of_pos_right _ (by positivity)
  rintro (_|(_|_)) <;> simp [W, handed, unit, policyPrecision, forecast, attemptG, returnG, high, low]
  · exact (Real.exp_le_exp.mpr (neg_le_neg beatsReturn.le)).trans (by simpa using h.le)
  · simpa using h.le
end
end DarkTower.WarMachine.LifecycleHoleChoice
