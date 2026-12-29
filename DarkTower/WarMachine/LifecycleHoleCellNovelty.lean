import DarkTower.WarMachine.LifecycleHoleAscentSupport

/-!
Each action fixes the unit in the next state and draws its cell from that
unit's positive counts. Exact reading preserves the cell forecast and risk.
The unit label lets the trial subtract its own expected novelty from G.
We compare scores, without a novelty posterior, product-state ascent or run.
-/
namespace DarkTower.WarMachine.LifecycleHoleCellNovelty
open DarkTower.AIF PolicyPrecision PolicyRollout PolicyHorizon
open LifecycleHoleChoice (O U high low equal pref)
open LifecycleHoleCandidates (Handed)
open LifecycleHoleCandidates.Examples (Index)
open LifecycleHoleAscentSupport (cellTrial)
open LifecycleHoleNovelty (A updated)
noncomputable section
local instance : Nonempty O := ⟨(none, .low)⟩
variable (a : U → O → ℝ) (ha : ∀ u o, 0 < a u o) (q : Belief O) (E : Handed Index) (β : PolicyTemperature)

def columns : Concentrations U O U 1 :=
  { LifecycleHoleNovelty.counts false 10 (by norm_num) with a := ⟨fun o u => a u o, fun o u => ha u o⟩ }

def forecast (u : U) : Belief O :=
  ⟨(columns a ha).model.A u, (columns a ha).model.A_nonneg u, (columns a ha).model.A_colsum u⟩

theorem columnLaw (u : U) (o : O) : (forecast a ha u).p o = a u o / ∑ z, a u z := rfl

def learnTrial : Trial (U × O) O U 1 :=
  let c := columns a ha
  let t := cellTrial (forecast a ha) q E β
  let n := c.trial β Nat.one_pos
  { gen := ⟨{
      B := fun u _ s => if s.1 = u then (forecast a ha u).p s.2 else 0
      B_nonneg := fun u _ _ => ite_nonneg ((forecast a ha u).nonneg _) le_rfl
      B_rowsum := by
        intro u s
        rw [Fintype.sum_prod_type]
        simp [Finset.sum_ite_irrel, (forecast a ha u).sum_one]
      A := fun s => t.gen.model.A s.2
      A_nonneg := fun s => t.gen.model.A_nonneg s.2
      A_colsum := fun s => t.gen.model.A_colsum s.2
      q₀ := fun s => if s.1 = none then q.p s.2 else 0
      q₀_nonneg := fun s => ite_nonneg (q.nonneg _) le_rfl
      q₀_sum := by rw [Fintype.sum_prod_type]; simp [Finset.sum_ite_irrel, q.sum_one]
    }, t.gen.C, t.gen.E⟩
    betaPrior := β
    horizon_pos := Nat.one_pos
    novelty := fun _ s => n.novelty s.2 s.1
    novelty_nonneg := fun _ s => n.novelty_nonneg s.2 s.1 }

local notation "T₀" => learnTrial a ha q E β
abbrev model := (T₀).gen.model
local notation "M₀" => model a ha q E β
theorem noveltyLaw (o : O) (s : U × O) :
    (T₀).novelty o s = (1 / a s.1 s.2 - 1 / ∑ z, a s.1 z) / 2 := rfl

variable (u : U)
theorem roll (s : U × O) : rolloutState M₀ (fun _ => u) 1 s =
    if s.1 = u then (forecast a ha u).p s.2 else 0 := by
  rw [rolloutState_succ, rolloutState_zero]
  change ∑ z, (if s.1 = u then (forecast a ha u).p s.2 else 0) * (M₀).q₀ z = _
  rw [← Finset.mul_sum, ForwardModel.q₀_sum, mul_one]

theorem predict : predictedOutcome M₀ (fun _ => u) 1 = (forecast a ha u).p := by
  funext o
  rw [predictedOutcome, Fintype.sum_prod_type]
  simp only [roll]
  simp [model, learnTrial, cellTrial]
theorem ambiguity : stepAmbiguity M₀ (fun _ => u) 1 = 0 := by
  simp [stepAmbiguity, rowEntropy, model, learnTrial, cellTrial]

def risk : ℝ := ∑ o, (forecast a ha u).p o * Real.log ((forecast a ha u).p o / pref o)
theorem riskEq : stepRisk M₀ (fun _ => u) 1 ((T₀).gen.C.mass 1) = ↑(risk a ha u) := by
  have pos (o) : 0 < (forecast a ha u).p o :=
    div_pos (ha u o) (Finset.sum_pos (fun i _ => ha u i) Finset.univ_nonempty)
  have h (o) : 0 < pref o := div_pos (LifecycleHoleAttemptModel.positive o) (by norm_num)
  unfold stepRisk
  rw [predict, if_neg (fun ⟨o, _, e⟩ => (h o).ne' e)]
  simp only [pos, if_true]
  rfl
theorem novelty : (T₀).noveltyStep M₀ (fun _ => u) 1 = 11 / (2 * ∑ o, a u o) := by
  rw [Trial.noveltyStep, Fintype.sum_prod_type]
  simp only [roll]
  simp [model, learnTrial, cellTrial, ite_mul, Finset.sum_ite_irrel]
  exact LifecycleHoleNovelty.mean β (columns a ha) u

def bel (_ : Policy U 1) (_ : ℕ) := some (initialBeliefAsBelief M₀)
def score : ℝ := risk a ha u - 11 / (2 * ∑ o, a u o)
theorem exactG (p : Policy U 1) : (T₀).gFrom (bel a ha q E β) p 0 = ↑(score a ha (p 0)) := by
  simp only [Trial.gFrom, bel, dif_pos Nat.one_pos, expectedFreeEnergy, horizonEFE_one,
    Trial.noveltyFrom, Nat.sub_zero, Fin.sum_univ_one, planningModel_initial]
  change stepRisk M₀ (fun _ => p 0) 1 ((T₀).gen.C.mass 1) +
    ↑(stepAmbiguity M₀ (fun _ => p 0) 1) - ↑((T₀).noveltyStep M₀ (fun _ => p 0) 1) = _
  rw [riskEq, ambiguity, novelty, EReal.coe_zero, add_zero, score, EReal.coe_sub]

theorem countLaw (v : U) (same : (forecast a ha u).p = (forecast a ha v).p)
    (smaller : ∑ o, a u o < ∑ o, a v o) :
    (T₀).gFrom (bel a ha q E β) (fun _ => u) 0 < (T₀).gFrom (bel a ha q E β) (fun _ => v) 0 := by
  rw [exactG, exactG, EReal.coe_lt_coe_iff]
  simp only [score, risk, same]
  have pos := Finset.sum_pos (fun o _ => ha u o) Finset.univ_nonempty
  exact sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num) (by positivity)
    (mul_lt_mul_of_pos_left smaller (by norm_num))) _

theorem control (h : ∀ i j, ∑ o, a i o = ∑ o, a j o) (v : U) :
    (T₀).noveltyStep M₀ (fun _ => u) 1 = (T₀).noveltyStep M₀ (fun _ => v) 1 ∧
    ((T₀).gFrom (bel a ha q E β) (fun _ => u) 0 < (T₀).gFrom (bel a ha q E β) (fun _ => v) 0 ↔
      stepRisk M₀ (fun _ => u) 1 ((T₀).gen.C.mass 1) < stepRisk M₀ (fun _ => v) 1 ((T₀).gen.C.mass 1)) := by
  rw [novelty, novelty, exactG, exactG, riskEq, riskEq]
  simp only [score, h u v, true_and, EReal.coe_lt_coe_iff, sub_lt_sub_iff_right]

theorem choose (h : ∀ v, score a ha u ≤ score a ha v) :
    (learnTrial a ha q equal β).SelectsFrom (bel a ha q equal β) (fun _ _ => 0) β 0 Nat.one_pos u := by
  intro v
  rw [SituatedReturnDominance.actionMassFrom_zero_eq_posterior, SituatedReturnDominance.actionMassFrom_zero_eq_posterior]
  apply ENNReal.div_le_div_right
  have hw (i : U) : (learnTrial a ha q equal β).gen.E.weight (fun _ => i) = 1 := by
    rcases i with _|(_|_) <;> rfl
  simp only [extendedPolicyWeight, hw, exactG, sub_zero, ← EReal.coe_mul, ← EReal.coe_neg,
    EReal.exp_coe, ENNReal.ofReal_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (h v) (policyPrecision_pos β).le)))

theorem countPick (v : U) (same : (forecast a ha u).p = (forecast a ha v).p)
    (smaller : ∑ o, a u o < ∑ o, a v o) (other : ∀ i, i ≠ u → i ≠ v → score a ha u ≤ score a ha i) :
    (learnTrial a ha q equal β).SelectsFrom (bel a ha q equal β) (fun _ _ => 0) β 0 Nat.one_pos u := by
  apply choose
  intro i
  by_cases hu : i = u
  · exact hu.symm ▸ le_rfl
  by_cases hv : i = v
  · subst i
    have h := countLaw a ha q equal β u v same smaller
    rw [exactG, exactG, EReal.coe_lt_coe_iff] at h
    exact h.le
  exact other i hu hv

def N (c : Concentrations U O U 1) :=
  let t := learnTrial (fun i o => c.a.conc o i) (fun i o => c.a.pos o i) q E β
  t.noveltyStep t.gen.model (fun _ => u) 1

theorem counts :
    let c := LifecycleHoleStartRisk.counts high low
    N q E β u c = 11/23 ∧ N q E β u (updated c) = if u = A then 11/25 else 11/23 := by
  have h (v : U) : ∑ o, (LifecycleHoleStartRisk.counts high low).a.conc o v = 23/2 := by
    change ∑ o, LifecycleHoleStartCounts.floored 10 (1/8) (LifecycleHoleStartRisk.source high low v) o = _
    rw [LifecycleHoleStartCounts.floorTotal]; norm_num
  dsimp only [N]
  rw [novelty, novelty, h]
  simp [updated, DirichletLearning.step, Finset.sum_add_distrib, h]
  split <;> norm_num
