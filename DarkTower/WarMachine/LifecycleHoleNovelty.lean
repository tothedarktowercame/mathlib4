import DarkTower.WarMachine.LifecycleHoleChoice
namespace DarkTower.WarMachine.LifecycleHoleNovelty
open DarkTower.AIF PolicyPrecision PolicyRollout PolicyHorizon
open LifecycleHoleChoice (O U unit equal)
open LifecycleHoleAttemptModel (provisionalPreference positive)
noncomputable section
abbrev A : U := some true
abbrev B : U := some false
def pass : O := (some .passingWitness, .low)
def fail : O := (some .recordedMismatch, .high)
def back : O := (none, .low)
local instance : Nonempty O := ⟨pass⟩
def fav (r : Bool) (s : U) := s.elim back (fun v => if r && v then fail else pass)
def scale (k : ℝ) (s : U) := if s = A then k else 10
def cell (x o : O) : ℝ := (if o = x then 3 else 0) + 1
theorem total (x : O) : ∑ o, cell x o = 15 := by
  norm_num [cell, Finset.sum_add_distrib, show Fintype.card O = 12 by decide]
variable (r : Bool) (k : ℝ) (hk : 0 < k) (β : PolicyTemperature)
def counts : Concentrations U O U 1 where
  a := ⟨fun o s => scale k s * cell (fav r s) o, fun o s => by
    unfold scale cell; split_ifs <;> positivity⟩
  b := fun u _ s => (if s = u then 1 else 0) + 1
  b_pos := by intros; split_ifs <;> norm_num
  c := provisionalPreference
  c_pos := positive
  d := fun _ => 1
  d_pos := fun _ => one_pos
  e := ⟨fun p => equal.weight (fun _ => unit (p 0)), fun _ => equal.nonneg _⟩
abbrev C := counts r k hk
abbrev X := (C r k hk).trial β Nat.one_pos
abbrev M := (C r k hk).model
theorem col (s : U) : ∑ o, (C r k hk).a.conc o s = scale k s * 15 := by
  simp only [C, counts, ← Finset.mul_sum, total]
theorem law (s : U) (o : O) : (M r k hk).A s o = cell (fav r s) o / 15 := by
  rw [Concentrations.model_A, col]
  exact mul_div_mul_left _ _ (by unfold scale; split <;> positivity)
theorem roll (u s : U) : rolloutState (M r k hk) (fun _ => u) 1 s = ((if s = u then 1 else 0) + 1)/4 := by
  rw [rolloutState_succ]
  simp only [rolloutState_zero, Concentrations.model_B, C, counts, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ForwardModel.q₀_sum]; norm_num [show Fintype.card U = 3 by decide]
theorem mean (c : Concentrations U O U 1) (s : U) :
    ∑ o, c.model.A s o * (c.trial β Nat.one_pos).novelty o s = 11 / (2 * ∑ o, c.a.conc o s) := by
  have e (o : O) : c.model.A s o * (c.trial β Nat.one_pos).novelty o s =
      (1 - c.model.A s o) / (2 * ∑ i, c.a.conc i s) := by
    have hc := c.a.pos o s
    have ht := Finset.sum_pos (fun i _ => c.a.pos i s) Finset.univ_nonempty
    rw [Concentrations.model_A, Concentrations.trial_novelty]; field_simp
  simp only [e, ← Finset.sum_div, Finset.sum_sub_distrib, ForwardModel.A_colsum]
  norm_num [show Fintype.card O = 12 by decide]
def R (u : U) := stepRisk (M r k hk) (fun _ => u) 1 ((C r k hk).preference.mass 1)
def N (u : U) := (X r k hk β).noveltyStep (M r k hk) (fun _ => u) 1
def H (u : U) := stepAmbiguity (M r k hk) (fun _ => u) 1
theorem ambiguity (u : U) : H r k hk u = -((4/15)*Real.log (4/15) + 11*(1/15)*Real.log (1/15)) := by
  have h (s : U) : rowEntropy (M r k hk) s = -((4/15)*Real.log (4/15) + 11*(1/15)*Real.log (1/15)) := by
    unfold rowEntropy
    have e (o : O) : (M r k hk).A s o * Real.log ((M r k hk).A s o) =
        (if o = fav r s then 4/15 * Real.log (4/15) - 1/15 * Real.log (1/15) else 0) + 1/15 * Real.log (1/15) := by
      rw [law]; unfold cell; split <;> norm_num
    simp [e, Finset.sum_add_distrib, show Fintype.card O = 12 by decide]; ring
  simp [H, stepAmbiguity, h, ← Finset.sum_mul, rolloutState_sum]
theorem novelty (u : U) :
    N r k hk β u = ((if A = u then 2 else 1) * (11 / (30*k)) + (if A = u then 2 else 3) * (11/300))/4 := by
  unfold N Trial.noveltyStep; simp only [M, X, mean, col, roll]
  rcases u with _|(_|_) <;> simp [scale, A] <;> ring
def z (r : Bool) (u : U) (o : O) : ℝ :=
  if o = pass then (if r then if u = B then 5/2 else 7/4 else if u = none then 5/2 else 13/4)
  else if o = fail then (if r then if u = A then 5/2 else 7/4 else 1)
  else if o = back then (if u = none then 5/2 else 7/4) else 1
theorem predict (u : U) (o : O) :
    predictedOutcome (M r k hk) (fun _ => u) 1 o = z r u o / 15 := by
  simp only [predictedOutcome, roll, law]
  rcases u with _|(_|_) <;> cases r <;> simp [fav, cell, z, A, B, pass, fail, back] <;> split_ifs <;> first | solve_by_elim | grind
def L (x y : ℝ) := x/15 * Real.log (x/y)
def K := (∑ o, L 1 (provisionalPreference o)) - L 1 4 - L 1 (1/4) - L 1 1 + Real.log (11/10)

theorem risk (u : U) : R r k hk u = ↑(L (z r u pass) 4 + L (z r u fail) (1/4) + L (z r u back) 1 + K) := by
  have t : ∑ o, (C r k hk).c o = 33/2 := LifecycleHoleChoice.totalWeight
  unfold R stepRisk
  rw [if_neg (fun ⟨o, _, h⟩ => (div_pos ((C r k hk).c_pos o) (Finset.sum_pos (fun _ _ => (C r k hk).c_pos _) Finset.univ_nonempty)).ne' h)]
  simp only [predict, Concentrations.preference, Preference.constant_mass, t]
  have e (o : O) : (if 0 < z r u o / 15 then z r u o / 15 * Real.log (z r u o / 15 / ((C r k hk).c o / (33/2))) else 0) =
      (if o = pass then L (z r u pass) 4 else 0) + (if o = fail then L (z r u fail) (1/4) else 0) +
      (if o = back then L (z r u back) 1 else 0) + L 1 (provisionalPreference o) -
      (if o = pass then L 1 4 else 0) - (if o = fail then L 1 (1/4) else 0) -
      (if o = back then L 1 1 else 0) + z r u o / 15 * Real.log (11/10) := by
    have pos : 0 < z r u o := by unfold z; split_ifs <;> norm_num
    rw [if_pos (div_pos pos (by norm_num : (15:ℝ) > 0))]
    change _ * Real.log (_ / (provisionalPreference o / (33/2))) = _
    rw [show z r u o / 15 / (provisionalPreference o / (33/2)) =
      z r u o / provisionalPreference o * (11/10) by field_simp; ring_nf,
      Real.log_mul (div_pos pos (positive o)).ne' (by norm_num), mul_add]
    by_cases h : o = pass
    · subst o; simp [L, provisionalPreference, pass, fail, back, LifecycleHoleAttemptModel.passWeight]
    by_cases h' : o = fail
    · subst o; simp [L, provisionalPreference, fail, pass, back, LifecycleHoleAttemptModel.failedWeight,
        LifecycleHoleAttemptModel.expensiveFactor]
      ring_nf
    by_cases h'' : o = back
    · subst o; simp [L, provisionalPreference, fail, pass, back]
    simp [z, h, h', h'', L]
  have sum : ∑ o, z r u o / 15 = 1 := by
    simp_rw [← predict r k hk u]
    exact predictedOutcome_sum _ _ _
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,one_mul]
  congr 1
  unfold K
  ring

def g (u : U) := (R r k hk u).toReal + H r k hk u - N r k hk β u
def bel (_ : Policy U 1) (_ : ℕ) := some (initialBeliefAsBelief (M r k hk))
def free (_ : Policy U 1) (_ : ℕ) : EReal := 0
theorem exactG (p : Policy U 1) : (X r k hk β).gFrom (bel r k hk) p 0 = ↑(g r k hk β (p 0)) := by
  simp only [Trial.gFrom, bel, dif_pos Nat.one_pos, expectedFreeEnergy, horizonEFE_one,
    Trial.noveltyFrom, Nat.sub_zero, Fin.sum_univ_one]
  change R r k hk (p 0) + ↑(H r k hk (p 0)) - ↑(N r k hk β (p 0)) = _
  rw [g, risk, EReal.toReal_coe]; simp only [EReal.coe_sub, EReal.coe_add]
def pick := (X r k hk β).SelectsFrom (bel r k hk) free β 0 Nat.one_pos
theorem choose (u : U) (h : ∀ v, g r k hk β u ≤ g r k hk β v) : pick r k hk β u := by
  intro v
  rw [SituatedReturnDominance.actionMassFrom_zero_eq_posterior, SituatedReturnDominance.actionMassFrom_zero_eq_posterior]
  apply ENNReal.div_le_div_right
  have hw (x : U) : (X r k hk β).gen.E.weight (fun _ => x) = 1 := by cases x with | none => rfl | some y => cases y <;> rfl
  simp only [extendedPolicyWeight, hw, free, exactG, sub_zero, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe, ENNReal.ofReal_one, one_mul]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (h v) (policyPrecision_pos β).le)))
theorem shift (x : ℝ) (hx : 0 < x) : L x (1/4) = L x 1 + x/15 * Real.log 4 := by
  unfold L
  rw [show x / (1/4) = x * 4 by ring, Real.log_mul hx.ne' (by norm_num), div_one, mul_add]

theorem gap : L (13/4) 4 + L (7/4) 1 < L (5/2) 4 + L (5/2) 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (13/16)/(5/8))
  have j := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (7/4)/(5/2))
  rw [Real.log_div (by norm_num) (by norm_num)] at h j
  have t := Real.log_two_gt_d9
  have e : Real.log (5/2) - Real.log (5/8) = 2 * Real.log 2 := by
    rw [← Real.log_div (by norm_num) (by norm_num), show (5:ℝ)/2/(5/8) = 2^2 by norm_num, Real.log_pow]; norm_num
  norm_num [L] at *; linarith
theorem failGap : L (5/2) 4 + L (7/4) (1/4) + 33/900 < L (7/4) 4 + L (5/2) (1/4) := by
  rw [shift _ (by norm_num), shift _ (by norm_num)]
  have t4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have t := Real.log_two_gt_d9; norm_num [L]
  rw [show (5:ℝ)/2 = (5/8)*2^2 by norm_num, show (7:ℝ)/4 = (7/16)*2^2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num; linarith
theorem reverseGap : L (5/2) 4 + L (7/4) 1 + 33/900 < L (7/4) 4 + L (5/2) 1 := by
  have t := Real.log_two_gt_d9; norm_num [L]
  rw [show (5:ℝ)/2 = (5/8)*2^2 by norm_num, show (7:ℝ)/4 = (7/16)*2^2 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  norm_num; linarith
theorem same : predictedOutcome (M false k hk) (fun _ => A) 1 = predictedOutcome (M false k hk) (fun _ => B) 1 ∧
    R false k hk A = R false k hk B ∧ H false k hk A = H false k hk B := by
  rw [ambiguity, ambiguity, risk, risk]; exact ⟨funext (fun o => by rw [predict, predict]; rfl), rfl, rfl⟩
theorem learning : N false 2 (by norm_num) β B < N false 2 (by norm_num) β A ∧
    g false 2 (by norm_num) β A < g false 2 (by norm_num) β B := by
  simp only [g, novelty, ambiguity, risk, EReal.toReal_coe]; simp [z, A, B, pass, fail, back]; norm_num
theorem chosen : pick false 2 (by norm_num) β A := by
  apply choose
  rintro (_|(_|_)) <;> simp only [g, novelty, ambiguity, risk, EReal.toReal_coe] <;> simp [z, A, pass, fail, back] <;> norm_num <;> linarith [gap]
theorem tie (v : Bool) : pick false 10 (by norm_num) β (some v) := by
  apply choose
  rintro (_|(_|_)) <;> cases v <;> simp only [g, novelty, ambiguity, risk, EReal.toReal_coe] <;> simp [z, A, pass, fail, back] <;> norm_num <;> linarith [gap]
theorem reversed : pick true 2 (by norm_num) β B := by
  apply choose
  rintro (_|(_|_)) <;> simp only [g, novelty, ambiguity, risk, EReal.toReal_coe] <;> simp [z, A, B, pass, fail, back] <;> norm_num <;> linarith [reverseGap, failGap]
def updated (c : Concentrations U O U 1) : Concentrations U O U 1 :=
  { c with
    a := DirichletLearning.step c.a (fun o => if o = pass then 1 else 0, fun s => if s = A then 1 else 0)
      (fun _ => ite_nonneg zero_le_one le_rfl) (fun _ => ite_nonneg zero_le_one le_rfl) }
theorem learned : let c := C false 2 (by norm_num); let d := updated c
    ∑ o, d.model.A A o * (d.trial β Nat.one_pos).novelty o A < ∑ o, c.model.A A o * (c.trial β Nat.one_pos).novelty o A := by
  dsimp only; rw [mean, mean, col]
  simp [updated, DirichletLearning.step, Finset.sum_add_distrib, col, scale]; norm_num
end
end DarkTower.WarMachine.LifecycleHoleNovelty
