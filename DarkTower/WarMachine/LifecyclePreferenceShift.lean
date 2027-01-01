import DarkTower.WarMachine.LifecyclePreferenceTable

/-! The effect of one learned pass on the two scores of the hole trial.
The information and cost forecasts are the same in both comparisons.
Only the cell corresponding to the observation gains weight. -/
namespace DarkTower.WarMachine.LifecyclePreferenceShift
open DarkTower.AIF.Carriers CascadeEFE LifecycleTurnEFE LifecycleTurnModel
open LifecycleFirstStep.Defaults (provisional)
open LifecycleCostLearning (Counts forecast score direct)
open LifecyclePreferenceLearning (lower strength mass total add hole)

open scoped Classical
noncomputable section
local instance : Nonempty SliceObservation := ⟨(none,.low)⟩

def passed (k : LifecycleTurn.CostBucket) : SliceObservation := (some .passingWitness,k)
def learned (k : LifecycleTurn.CostBucket) := hole (add lower (passed k))
def rise := Real.log ((strength + 1) / strength)
def reward (k : LifecycleTurn.CostBucket) :=
  Real.log ((lower.conc (passed k) () + 1) / lower.conc (passed k) ())

theorem price (k : LifecycleTurn.CostBucket) (q : ProbabilityKernel Unit SliceObservation)
    (u : NormalizedAtOne (learned k)) (v : NormalizedAtOne provisional.preference) :
    pragmaticCost q (preferenceKernel (learned k) u) =
      pragmaticCost q (preferenceKernel provisional.preference v) +
      rise - q.mass () (passed k) * reward k := by
  let f := q.mass ()
  have changeAt (o : SliceObservation) :
      f o * Real.log (mass (add lower (passed k)) o) =
      f o * Real.log (mass lower o) - f o * rise +
        (if o = passed k then f o * reward k else 0) := by
    have d := LifecyclePreferenceLearning.Example.shifted lower (passed k) o 1 (by norm_num : (0:ℝ) < 1)
    rw [show LifecyclePreferenceLearning.times lower (passed k) 1 = add lower (passed k) from rfl,
      Real.log_div one_ne_zero (LifecyclePreferenceLearning.positive _ _).ne',
      Real.log_div one_ne_zero (LifecyclePreferenceLearning.positive _ _).ne',
      Real.log_one,LifecyclePreferenceLearning.lowerStart.1] at d
    unfold rise reward
    by_cases h : o = passed k
    · subst o
      simp only [if_true] at d ⊢
      linarith [congrArg (fun x => f (passed k) * x) d]
    · simp only [if_neg h] at d ⊢
      linarith [congrArg (fun x => f o * x) d]
  have z (x y : ℝ) : (if x = 0 then 0 else x * y) = x * y := by split <;> simp_all
  have original : provisional.preference.mass 1 = mass lower := by rw [← LifecyclePreferenceLearning.lowerStart.2]; rfl
  simp only [pragmaticCost,preferenceKernel,finiteKernel,learned,hole,original,z,show q.mass () = f from rfl]
  simp only [changeAt,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
    show ∑ o, f o = 1 from kernel_sum _ _,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ring

theorem scores (tab : Counts) (k : LifecycleTurn.CostBucket) (b : ℚ) :
    let a := score tab .attemptFill b .attempt
    let r := score tab .stop b .returnToOperator
    score tab .attemptFill b .attempt (learned k) = a + (↑(rise -
      attemptPrediction provisional.instrument (forecast tab .attemptFill).mass (forecast tab .stop).mass
        (max 0 (min 1 b)) (passed k) * reward k) : EReal) ∧
    score tab .stop b .returnToOperator (learned k) = r + (rise : EReal) := by
  have n : NormalizedAtOne (learned k) := LifecyclePreferenceLearning.normalized _
  have n' : NormalizedAtOne provisional.preference := LifecycleHoleChoice.prefSum
  have ok (p : SliceObservation → ℝ) : SupportsPrediction (learned k) p :=
    fun o _ => (LifecyclePreferenceLearning.positive _ o).ne'
  have ok' (p : SliceObservation → ℝ) : SupportsPrediction provisional.preference p :=
    fun o _ => (LifecycleHoleChoice.prefPos o).ne'
  have back := LifecycleCostLearning.positive tab .stop .low
  simp only [score,direct,LifecycleFirstStep.obs,ite_self,if_true,
    show (fun _ : Fin 1 => SliceAction.attempt) = attemptPolicy from rfl,
    show (fun _ : Fin 1 => SliceAction.returnToOperator) = returnPolicy from rfl]
  constructor
  · rw [attempt_expectedFreeEnergy_eq_pragmaticCost_sub_information _ _ _ _ _ _ _ _ _ _ _ _ back n (ok _),
        attempt_expectedFreeEnergy_eq_pragmaticCost_sub_information _ _ _ _ _ _ _ _ _ _ _ _ back n' (ok' _),
        price k _ n n',attempt_push_eq_predictedOutcome _ _ _ _ _ _ _ _ _ _,
        attempt_predictedOutcome,← EReal.coe_add]
    congr 1
    ring
    exact (forecast tab .stop).sum_one
  · rw [return_expectedFreeEnergy_eq_pragmaticCost _ _ _ _ _ _ _ _ _ _ _ _ back n (ok _),
        return_expectedFreeEnergy_eq_pragmaticCost _ _ _ _ _ _ _ _ _ _ _ _ back n' (ok' _),
        price k _ n n',return_push_eq_predictedOutcome _ _ _ _ _ _ _ _ _ _,
        return_predictedOutcome,← EReal.coe_add]
    simp [returnPrediction,passed,likelihood,LifecycleTurn.adapterLikelihood,
      show (Finset.univ : Finset SliceState) =
        {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide]
    exact (forecast tab .stop).sum_one

theorem half (tab : Counts) (k : LifecycleTurn.CostBucket) :
    LifecycleCostLearning.wins tab (1/2) (learned k) := by
  have h := scores tab k (1/2)
  have stop := (scores tab k provisional.adequacy).2
  have p := lower.pos (passed k) ()
  have g : 0 ≤ reward k := Real.log_nonneg (by apply (le_div_iff₀ p).mpr; linarith)
  have x : 0 ≤ attemptPrediction provisional.instrument (forecast tab .attemptFill).mass
      (forecast tab .stop).mass (max 0 (min 1 (1/2))) (passed k) := by
    let a := forecast tab .attemptFill
    let r := forecast tab .stop
    rw [← attempt_predictedOutcome provisional.instrument a.mass r.mass a.nonneg a.sum_one
      r.nonneg r.sum_one _ (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)),
      ← attempt_push_eq_predictedOutcome]
    exact ProbabilityKernel.nonnegative _ _ _
  have wins := LifecycleCostLearning.halfWins tab
  unfold LifecycleCostLearning.wins at wins ⊢
  rw [h.1,stop]
  exact lt_of_le_of_lt (add_le_add_right (EReal.coe_le_coe_iff.mpr (sub_le_self _ (mul_nonneg x g))) _)
    (EReal.add_lt_add_right_coe wins rise)

end
end DarkTower.WarMachine.LifecyclePreferenceShift
