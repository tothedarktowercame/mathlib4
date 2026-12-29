import DarkTower.WarMachine.SelectionMissionScore
import DarkTower.WarMachine.TaskTurnReadouts
import DarkTower.AIF.HabitSupport
import DarkTower.WarMachine.SituatedReturnDominance
namespace DarkTower.WarMachine.SelectionMissionChoice
open DarkTower.AIF DarkTower.AIF.PolicyPrecision DarkTower.AIF.PolicyRollout
open DarkTower.AIF.PolicyHorizon SelectionMissionScore SelectionBenefitScore
open SelectionR1 CTauClassPreference TaskTurnReadouts
noncomputable section
abbrev Score := Option (Except CascadeCoApplyG.Refusal ℝ)
variable {M : Type} (β : PolicyTemperature) (E : Habit M) (F : M → ℝ)
  (s : M → Score) (g : M → ℝ)
/-- The requested joint scaling passes γF to the shared weight, which subtracts F separately. -/
def scaled (m : M) : EReal := ↑(policyPrecision β * F m)
def weight (m : M) : Option ENNReal :=
  match s m with
  | some (.ok x) => some (extendedPolicyWeight β E (scaled β F) (fun _ => ↑x) m)
  | _ => none
theorem formula (m : M) (h : s m = some (.ok (g m))) :
    weight β E F s m = some (ENNReal.ofReal (E.weight m) *
      ENNReal.ofReal (Real.exp (-(policyPrecision β * (F m + g m))))) := by
  simp only [weight, h, extendedPolicyWeight, scaled, ← EReal.coe_mul, ← EReal.coe_neg,
    ← EReal.coe_sub, EReal.exp_coe]; ring_nf
def posterior [Fintype M] (_h : ∀ m, s m = some (.ok (g m))) (_live : ∃ m, 0 < E.weight m) (m : M) : ENNReal :=
  extendedPolicyPosterior β E (scaled β F) (fun i => ↑(g i)) m
theorem normalized [Fintype M] (h : ∀ m, s m = some (.ok (g m))) (live : ∃ m, 0 < E.weight m) :
    ∑ m, (posterior β E F s g h live m).toReal = 1 := by
  obtain ⟨m, hm⟩ := live
  exact PrecisionExists.sum_toReal_posterior _ _ _ _ (fun _ => EReal.coe_ne_bot _) (fun _ => EReal.coe_ne_bot _)
    ⟨m, (PrecisionExists.weightOf_ne_zero_iff _ _ _).mpr ⟨hm.ne', EReal.coe_ne_top _, EReal.coe_ne_top _⟩⟩
theorem zeroHabit [Fintype M] (h : ∀ m, s m = some (.ok (g m))) (m : M)
    (live : ∃ i, 0 < E.weight i) (hz : E.weight m = 0) : posterior β E F s g h live m = 0 :=
  extendedPolicyPosterior_eq_zero_of_habit_zero _ _ _ _ _ hz
theorem missingWeight (m : M) (h : s m = none) : weight β E F s m = none := by simp [weight, h]
theorem refusedWeight (m : M) (d : CascadeCoApplyG.Refusal) (h : s m = some (.error d)) :
    weight β E F s m = none := by simp [weight, h]
def q (l : Bool → Option Bool) (m : Bool) := (l m).elim 1 (fun b => belowMass (readings b))
def G (l : Bool → Option Bool) (m : Bool) := riskTwo (q l m) (11 / 23) (1 / 23) - 1 / 4
theorem ok (l : Bool → Option Bool) (m : Bool) : some (scores l m) = some (.ok (G l m)) := by
  simp only [scores, missionScore, G, q]
  cases l m with
  | none => exact congrArg some (score 1 zero_le_one le_rfl)
  | some b => exact congrArg some (score _ (belowMass_mem (readings b)).1 (belowMass_mem _).2)
def mass (l : Bool → Option Bool) (f : ℝ) :=
  posterior β (Habit.uniform _) (fun _ => f) (fun m => some (scores l m)) (G l) (ok l) ⟨false, one_pos⟩
theorem constantF (l : Bool → Option Bool) (f : ℝ) (m : Bool) :
    mass β l f m = extendedPolicyPosterior β (Habit.uniform _) (fun _ => ↑f) (fun i => ↑(G l i)) m :=
  (extendedPolicyPosterior_const _ _ (policyPrecision β * f) _ _).trans
    (extendedPolicyPosterior_const _ _ f _ _).symm
theorem ranking (f : ℝ) : mass β links f false < mass β links f true := by
  obtain ⟨a, b, ha, hb, h⟩ := lower
  have lt : G links true < G links false := by
    have e₁ := ok links false; have e₂ := ok links true
    simp [ha, hb] at e₁ e₂; exact e₂ ▸ e₁ ▸ h
  let w := extendedPolicyWeight β (Habit.uniform _) (scaled β (fun _ => f)) (fun i => ↑(G links i))
  have eq (m : Bool) : w m = ENNReal.ofReal (Real.exp (-(policyPrecision β * (f + G links m)))) := by
    simpa [weight, ok, w, Habit.uniform, extendedPolicyWeight] using formula β (Habit.uniform _) (fun _ => f)
      (fun i => some (scores links i)) (G links) m (ok links m)
  have hw : w false < w true := by
    rw [eq, eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
      (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left (add_lt_add_right lt f) (policyPrecision_pos β))))
  apply ENNReal.div_lt_div_right _ _ hw
  · exact ((zero_le.trans_lt hw).trans_le (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ true))).ne'
  · exact ENNReal.sum_ne_top.mpr fun m _ => by change w m ≠ ⊤; rw [eq]; exact ENNReal.ofReal_ne_top
theorem swapMass (f : ℝ) (m : Bool) : mass β swapped f m = mass β links f (!m) := by
  unfold mass posterior extendedPolicyPosterior; cases m <;> simp [add_comm, G, q, swapped, links, Habit.uniform, extendedPolicyWeight, scaled]
theorem tie (f : ℝ) :
    mass β (fun _ => some false) f false = mass β (fun _ => some false) f true := rfl
variable (l : Bool → Option Bool)
def row (m : Bool) (x : Bool) : ℝ := if x then q l m else 1 - q l m
def obs (x : Bool) : EndingClass := if x then .focused else .unrelated
def trial : Trial Bool EndingClass Bool 1 where
  gen := ⟨⟨fun m _ => row l m, fun m _ x => by
    cases h : l m with
    | none => cases x <;> simp [row, q, h]
    | some b => cases x <;> simp [row, q, h, (belowMass_mem _).1, sub_nonneg.mpr (belowMass_mem _).2],
    fun m _ => by simp [row], fun x d => if d = obs x then 1 else 0,
    fun _ _ => ite_nonneg zero_le_one le_rfl, fun _ => by simp,
    fun x => if x then 1 else 0, fun _ => ite_nonneg zero_le_one le_rfl, by simp⟩,
    Preference.constant ((pref 0).mass ()) ((pref 0).nonnegative ()), Habit.uniform _⟩
  betaPrior := ⟨1, one_pos⟩
  horizon_pos := Nat.one_pos
  novelty := fun _ _ => 1 / 4
  novelty_nonneg := by intros; norm_num
def join : Join EndingClass Bool Bool EndingClass where
  descend := fun _ q => q
  descend_nonneg := fun _ _ _ h => h
  descend_sum := fun _ _ _ h => h
  up := fun _ d => if d = .focused then 1 else 0
  kernel := fun _ _ _ => 1
  kernel_nonneg := fun _ _ _ _ => zero_le_one
def passed : ℕ → Bool → ℝ := fun _ _ => 1 / 2
abbrev bel := taskBelief (trial l) join passed
abbrev free := taskF (trial l) join passed
theorem seen (π : Policy Bool 1) : ((bel l) π 0).isSome :=
  (trial l).softBeliefUnder_isSome_of_pos _ _ _ (fun _ _ => one_pos) π 0
theorem freeZero (π : Policy Bool 1) : (free l) π 0 = 0 := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (seen l π)
  change (trial l).softStepFreeEnergy _ _ _ π 0 = 0
  rw [(trial l).softStepFreeEnergy_zero _ _ _ π hb, predictedState_noTransition]
  simp [softEvidence, softLikelihood, join, initialBeliefAsBelief, trial]
theorem exactG (π : Policy Bool 1) : (trial l).gFrom (bel l) π 0 = ↑(G l (π 0)) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (seen l π)
  let M := planningModel (trial l).gen.model b
  let σ := policySeq (Nat.sub_pos_of_lt (show 0 < 1 from Nat.one_pos)) (restOfPolicy π 0)
  have r (x) : rolloutState M σ 1 x = row l (π 0) x := by
    change (∑ y, row l (π 0) x * b.p y) = _
    rw [← Finset.mul_sum, b.sum_one, mul_one]
  have h (d) : predictedOutcome M σ 1 d =
      if d = .focused then q l (π 0) else if d = .unrelated then 1 - q l (π 0) else 0 := by
    simp only [predictedOutcome, r]
    simp [M, trial, obs, row]; split_ifs <;> simp_all
  simp only [Trial.gFrom, hb, dif_pos Nat.one_pos, expectedFreeEnergy, horizonEFE_one,
    Trial.noveltyFrom, Nat.sub_zero, Fin.sum_univ_one]
  change stepTerm M σ 1 ((trial l).gen.C.shift 0).mass - ↑((trial l).noveltyStep M σ 1) = _
  unfold stepTerm stepRisk; rw [if_neg (fun ⟨d, _, hd⟩ => (positive d).ne' hd)]
  simp only [h, stepAmbiguity, rowEntropy, Trial.noveltyStep, r, M, planningModel_A]
  rw [show (Finset.univ : Finset EndingClass) = {.focused, .related, .unrelated, .stopTheLine, .notYetEvaluated} by decide]
  simp [trial, obs, row, Preference.shift, pref, CascadeCoApplyG.classKernel, classPreference, terminalPreference, G, riskTwo]
  cases hm : l (π 0) with
  | none => norm_num [q, hm]; rw [← EReal.coe_one, ← EReal.coe_sub]; simp
  | some b => cases b <;> norm_num [q, hm, readings, belowMass, capability] <;>
      rw [← EReal.coe_one] <;> simp only [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_mul] <;> congr 1 <;> ring
theorem taskMass (m : Bool) : (trial l).actionMassFrom (bel l) (free l) β 0 Nat.one_pos m = mass β l 0 m := by
  rw [SituatedReturnDominance.actionMassFrom_zero_eq_posterior, constantF]
  let e : Policy Bool 1 ≃ Bool :=
    ⟨fun p => p 0, fun u _ => u, fun p => funext (fun i => by fin_cases i; rfl), fun _ => rfl⟩
  unfold Trial.posteriorFrom extendedPolicyPosterior
  have hw (p : Policy Bool 1) : extendedPolicyWeight β (trial l).gen.E (fun i => (free l) i 0)
      (fun i => (trial l).gFrom (bel l) i 0) p =
      extendedPolicyWeight β (Habit.uniform _) (fun _ => ↑(0 : ℝ)) (fun i => ↑(G l i)) (e p) := by
    simp only [extendedPolicyWeight, freeZero, exactG]
    rfl
  rw [hw, Fintype.sum_equiv e _ _ hw]; rfl
theorem selected : (trial links).SelectsFrom (bel links) (free links) β 0 Nat.one_pos true := by
  intro u; rw [taskMass, taskMass]; cases u
  · exact (ranking β 0).le
  · exact le_rfl
theorem tied (m : Bool) : (trial (fun _ => some false)).SelectsFrom
    (bel (fun _ => some false)) (free (fun _ => some false)) β 0 Nat.one_pos m := by
  intro u; rw [taskMass, taskMass]; cases u <;> cases m <;> exact le_rfl
theorem missingCase : weight β (Habit.uniform _) (fun _ => 0)
    (checkedScore links (fun b => if b then none else some (readings false))) true = none :=
  missingWeight _ _ _ _ _ missing
theorem excluded : posterior β (⟨fun b => if b then 0 else 1, by intro b; cases b <;> simp⟩ : Habit Bool)
    (fun _ => 0) (fun m => some (scores links m)) (G links) (ok links) ⟨false, one_pos⟩ true = 0 :=
  zeroHabit _ _ _ _ _ _ _ _ rfl
end
end DarkTower.WarMachine.SelectionMissionChoice
