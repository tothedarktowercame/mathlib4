import DarkTower.WarMachine.LifecycleHoleAscent
import DarkTower.AIF.ScaledLikelihood

/-!
The cell-state trial reads its state exactly. With positive forecasts, a
supported policy and positive initial evidence, the last estimate is the
observed cell. Zero initial evidence instead eliminates every policy.
The floored instance retains the old initial point. No StoppedReadingDeepRunWithHabit witness,
lower carry or unit-state posterior equivalence is shown.
-/
namespace DarkTower.WarMachine.LifecycleHoleAscentSupport
open DarkTower.AIF PolicyPrecision ExactBeliefTrajectory
open LifecycleHoleAscent (point holeUp pointUp dest)
open LifecycleHoleChoice (O U unit pref high low equal)
open LifecycleHoleCandidates (Handed)
open LifecycleHoleCandidates.Examples (Index)
open LifecycleHoleAttemptModel (positive returning)
noncomputable section

def cellTrial (f : U → Belief O) (q : Belief O) (E : Handed Index) (β : PolicyTemperature) :
    Trial O O U 1 where
  gen := ⟨⟨fun u _ => (f u).p, fun u _ => (f u).nonneg, fun u _ => (f u).sum_one,
    fun x o => if o = x then 1 else 0, fun _ _ => ite_nonneg zero_le_one le_rfl,
    fun _ => by simp, q.p, q.nonneg, q.sum_one⟩,
    Preference.constant pref (fun o => (div_pos (positive o) (by norm_num)).le),
    ⟨fun p => E.weight (fun _ => unit (p 0)), fun _ => E.nonneg _⟩⟩
  betaPrior := β
  horizon_pos := Nat.one_pos
  novelty := fun _ _ => 0
  novelty_nonneg := fun _ _ => le_rfl

variable {f : U → Belief O} {q : Belief O} {E : Handed Index} {β : PolicyTemperature}
  (r : TrialRun (cellTrial f q E β))

theorem last : r.stateEstimate 1 = point (r.obs 1) ↔ ∑ π, r.finalPosterior π = 1 := by
  let t := cellTrial f q E β
  have eq : r.stateEstimate 1 = fun x => (∑ π, r.finalPosterior π) * point (r.obs 1) x := by
    funext x
    change (∑ π, r.finalPosterior π * t.softSmoothedMass t.gen.model.A (pointStream r.obs) π 1 x) = _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro π _
    cases h : t.beliefUnder r.obs π 1 with
    | none => rw [r.finalPosterior_eq, t.policyPosterior_of_ruledOut r.obs _ _ π h]; simp
    | some b =>
      rw [← t.softSmoothedMassUpTo_last, t.softSmoothedMassUpTo_self r.obs π 1 x h]
      have off (y : O) (hy : y ≠ r.obs 1) : b.p y = 0 := by
        rw [(t.beliefUnder_eq_fwd r.obs π 1 b h).2]
        simp [Trial.fwd, Smoothing.fwd, t, cellTrial, Ne.symm hy]
      by_cases hx : x = r.obs 1
      · subst x
        have hsum := b.sum_one
        rw [Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) (fun y _ => off y)] at hsum
        simp [point, hsum]
      · simp [point, hx, off x hx]
  rw [eq]
  exact ⟨fun h => by simpa [point] using congrFun h (r.obs 1), fun h => by simp [h]⟩
theorem initial (o : ℕ → O) (π : Policy U 1) :
    (cellTrial f q E β).beliefUnder o π 0 = none ↔ q.p (o 0) = 0 := by
  rw [Trial.beliefUnder, bayesUpdate_eq_none_iff, observationProbability, predictedState_noTransition]
  simp [cellTrial, initialBeliefAsBelief]

theorem supported (hf : ∀ u o, 0 < (f u).p o)
    (he : ∃ π, 0 < (cellTrial f q E β).gen.E.weight π) (h0 : 0 < q.p (r.obs 0)) :
    (∑ π, r.finalPosterior π) = 1 ∧ r.stateEstimate 1 = point (r.obs 1) := by
  let t := cellTrial f q E β
  have live (π : Policy U 1) : t.beliefUnder r.obs π 1 ≠ none := by
    have h : t.beliefUnder r.obs π 0 ≠ none := mt (initial r.obs π).mp h0.ne'
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp h
    rw [t.beliefUnder_succ r.obs π 0 hb, Ne, bayesUpdate_eq_none_iff]
    simp [observationProbability, predictedState, t, cellTrial, ← Finset.mul_sum, b.sum_one,
      (hf _ _).ne']
  have total : ∑ π, r.finalPosterior π = 1 := by
    simp only [TrialRun.finalPosterior_eq, Trial.policyPosterior]
    apply PrecisionExists.sum_toReal_posterior _ _ _ _ (fun π => t.freeEnergy_ne_bot r.obs π 1)
    · intro π; unfold Trial.expectedFreeEnergy; cases t.beliefUnder r.obs π 1 <;> simp
    obtain ⟨π, hπ⟩ := he
    refine ⟨π, (PrecisionExists.weightOf_ne_zero_iff _ _ _).mpr
      ⟨hπ.ne', mt (t.freeEnergy_eq_top_iff r.obs π 1).mp (live π), ?_⟩⟩
    unfold Trial.expectedFreeEnergy
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (live π)
    rw [hb]
    simp
  exact ⟨total, (last r).mpr total⟩

theorem zeroInitial (h : q.p (r.obs 0) = 0) : ∑ π, r.finalPosterior π = 0 := by
  apply Finset.sum_eq_zero
  intro π _
  let t := cellTrial f q E β
  have lost := t.beliefUnder_none_succ r.obs π 0 ((initial r.obs π).mpr h)
  rw [r.finalPosterior_eq, t.policyPosterior_of_ruledOut r.obs _ _ π lost]
  simp

abbrev floored (β : PolicyTemperature) :=
  cellTrial (fun u => (LifecycleHoleStartRisk.forecast u).predicted) returning.predicted equal β

local instance : Nonempty O := ⟨(none, .low)⟩
theorem fullSupport (u : U) (o : O) : 0 < (LifecycleHoleStartRisk.forecast u).predicted.p o := by
  change 0 < (LifecycleHoleStartRisk.counts high low).model.A u o
  rw [LifecycleHoleStartRisk.law]
  have h := (LifecycleHoleStartRisk.source high low u).predicted.nonneg o
  positivity

def pass : O := (some .passingWitness, .medium)
def readings (first : O) (n : ℕ) := if n = 0 then first else pass

theorem runExists (first : O) : ∃ r : TrialRun (floored β), r.obs = readings first := by
  let t := floored β
  let o := readings first
  have settled : t.PrecisionSettled o β 0 := by
    have eq (π) : t.policyPosterior o β 0 π = t.policyPrior o β 0 π := by
      by_cases h : returning.predicted.p first = 0
      · have lost : t.beliefUnder o π 0 = none := (initial o π).mpr h
        rw [t.policyPosterior_of_ruledOut o β 0 π lost, Trial.policyPrior]
        unfold extendedPolicyPosterior
        simp [extendedPolicyWeight, Trial.expectedFreeEnergy, lost, EReal.coe_mul_top_of_pos (policyPrecision_pos β)]
      have ok (p) : t.beliefUnder o p 0 ≠ none := mt (initial o p).mp h
      have f0 (p) : t.freeEnergy o p 0 = ↑(-Real.log (returning.predicted.p first)) := by
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp (ok p)
        rw [Trial.freeEnergy, t.stepFreeEnergy_zero o p hb, observationProbability, predictedState_noTransition]
        simp [t, o, readings, cellTrial]
      unfold Trial.policyPosterior Trial.policyPrior
      rw [funext f0]
      exact extendedPolicyPosterior_const _ _ _ _ _
    simp only [Trial.PrecisionSettled, Trial.precisionError, eq, sub_self, zero_mul, Finset.sum_const_zero, add_zero]
    exact sub_self _
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ (t.actionMass o β 0 Nat.one_pos) Finset.univ_nonempty
  refine ⟨⟨o, fun _ => ⟨β, u⟩, ?_⟩, rfl⟩
  intro i
  fin_cases i
  exact ⟨settled, fun v => hu v (Finset.mem_univ _)⟩

theorem mediumPass {V : Type} [DecidableEq V] (s w : Finset V) :
    ∃ r : TrialRun (floored β), r.obs 0 = (none, .low) ∧ r.obs 1 = pass ∧
      (∑ π, r.finalPosterior π) = 1 ∧ r.stateEstimate 1 = point pass ∧
      holeUp s w (r.stateEstimate 1) = point (s ∪ w) := by
  obtain ⟨r, hr⟩ := runExists (β := β) (none, .low)
  have h := supported r fullSupport ⟨fun _ => none, by norm_num [floored, cellTrial, equal,
    LifecycleHoleChoice.handed, unit]⟩ (by rw [hr]; simp [readings, returning])
  rw [show r.obs 1 = pass from congrFun hr 1] at h
  refine ⟨r, congrFun hr 0, congrFun hr 1, h.1, h.2, ?_⟩
  rw [show r.stateEstimate 1 = point pass from h.2, pointUp]; rfl

theorem control : ∃ r : TrialRun (floored β), r.obs 0 = pass ∧ r.obs 1 = pass ∧
    (∑ π, r.finalPosterior π) = 0 ∧ r.stateEstimate 1 ≠ point pass := by
  obtain ⟨r, hr⟩ := runExists (β := β) pass
  have h := zeroInitial r (by rw [hr]; simp [readings, returning, pass])
  refine ⟨r, congrFun hr 0, congrFun hr 1, h, ?_⟩
  rw [← show r.obs 1 = pass from congrFun hr 1, ne_eq, last r, h]
  norm_num
