import DarkTower.WarMachine.LifecycleCostTable
import DarkTower.AIF.Forgetting

/-!
Cost novelty in the one-step hole trial. The provisional settings are
LifecycleCostLearning.settings and LifecycleFirstStep.Defaults.provisional.
The machine pools receipts across missions by action kind. A finer pool
would also need a stable mission id and row id on each receipt.

Use the likelihood counts for the four costs alone. The instrument is
fixed. Neither its verdicts nor the impossible cells of the joint
likelihood acquire counts. No change to the live choice in this file. A missing frame, an unknown
cost or an incomplete cost cannot earn novelty. The counts alone say
nothing about whether the next action will have a whole measurement.
-/
namespace DarkTower.WarMachine.LifecycleCostNovelty
open DarkTower.AIF PolicyRollout ExactBeliefTrajectory PolicyHorizon
open LifecycleCostLearning
open LifecycleFirstStep.Defaults (provisional)
open LifecycleTurn (CostBucket ClaimTruth Probe ObservationValue)
open LifecycleTurnModel (SliceState SliceObservation SliceAction DeclaredPreference)
open LifecycleTurnEFE
open Filter
noncomputable section

local instance : Nonempty Kind := ⟨.stop⟩
local instance : Nonempty CostBucket := ⟨.low⟩

/-- Only the likelihood projection is used. The other fields are witnesses
for Concentrations, never the transitions, preferences or start of the click. -/
def columns (c : Counts) : Concentrations Kind CostBucket Kind 1 where
  a := c.params
  b := fun _ _ _ => 1
  b_pos := fun _ _ _ => one_pos
  c := fun _ => 1
  c_pos := fun _ => one_pos
  d := fun _ => 1
  d_pos := fun _ => one_pos
  e := Habit.uniform _

def total (c : Counts) (a : Kind) : ℝ := ∑ k, c.params.conc k a

theorem totalPos (c : Counts) (a : Kind) : 0 < total c a :=
  Finset.sum_pos (fun k _ => c.params.pos k a) Finset.univ_nonempty

theorem forecastLaw (c : Counts) (a : Kind) (k : CostBucket) :
    (columns c).model.A a k = (forecast c a).mass k :=
  (readColumn c a k).symm

def W (c : Counts) (a : Kind) (k : CostBucket) :=
  ((columns c).trial ⟨1,one_pos⟩ Nat.one_pos).novelty k a

theorem cell (c : Counts) (a : Kind) (k : CostBucket) :
    W c a k = (1 / c.params.conc k a - 1 / total c a) / 2 :=
  (columns c).trial_novelty _ _ _ _

theorem nonnegative (c : Counts) (a : Kind) (k : CostBucket) : 0 ≤ W c a k :=
  ((columns c).trial ⟨1,one_pos⟩ Nat.one_pos).novelty_nonneg k a

theorem retained (c : Counts) : (columns c).forget ForgetRates.one = columns c :=
  (columns c).forget_one

theorem measured (t : Table) (r : Receipt) (k : CostBucket)
    (freshId : r.id ∉ t.seen) (whole : r.mark = .whole k) :
    (update t r).counts.params = DirichletLearning.step t.counts.params
      (fun j => if j = k then 1 else 0, fun u => if u = r.kind then 1 else 0)
      (by intro j; dsimp; split <;> norm_num) (by intro u; dsimp; split <;> norm_num) := by
  rw [update, if_neg freshId, whole]
  exact addStep _ _ _

/-- Count a receipt only on its first appearance and only with a whole cost. -/
def earned (t : Table) (r : Receipt) : ℝ :=
  if r.id ∈ t.seen then 0 else
    match r.level with
    | none => 0
    | some k => W t.counts r.kind k

theorem missing (t : Table) (r : Receipt) (h : r.level = none) :
    earned t r = 0 ∧ (update t r).counts = t.counts := by
  constructor
  · simp [earned,h]
  · by_cases used : r.id ∈ t.seen
    · simp [update,used]
    cases e : r.mark with
    | whole => simp [Receipt.level,e] at h
    | unknown jobs => exact (unknownStep t r used jobs e).1
    | incomplete k jobs => exact (partialStep t r used k jobs e).1

theorem duplicate (t : Table) (r : Receipt) :
    earned (update t r) r = 0 ∧ update (update t r) r = update t r := by
  refine ⟨?_,once t r⟩
  by_cases used : r.id ∈ t.seen
  · simp [earned,update,used]
  cases e : r.mark <;> simp [earned,update,used,e]

def bonus (c : Counts) (a : Kind) : ℝ := 3 / (2 * total c a)

theorem average (c : Counts) (a : Kind) :
    ∑ k, ((forecast c a).mass k : ℝ) * W c a k = bonus c a := by
  have pos := (totalPos c a).ne'
  simp_rw [readColumn, cell]
  change ∑ k, (c.params.conc k a / total c a) *
    ((1 / c.params.conc k a - 1 / total c a) / 2) = _
  calc
    _ = ∑ k, (1 / total c a - (c.params.conc k a / total c a) / total c a) / 2 := by
      apply Finset.sum_congr rfl
      intro k _
      field_simp [pos,(c.params.pos k a).ne']
    _ = bonus c a := by
      rw [← Finset.sum_div,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_div]
      simp only [Finset.sum_const,Finset.card_univ,show Fintype.card CostBucket = 4 by decide,
        nsmul_eq_mul,Nat.cast_ofNat,bonus]
      rw [← Finset.sum_div]
      change (4 * 1 / total c a - total c a / total c a / total c a) / 2 = _
      field_simp [pos]
      ring

theorem nextTotal (c : Counts) (a : Kind) (k : CostBucket) :
    total (add c a k) a = total c a + 1 := by
  simp [total,Counts.params,add,← Rat.cast_sum,Finset.sum_add_distrib]

theorem smaller (t : Table) (r : Receipt) (k : CostBucket)
    (freshId : r.id ∉ t.seen) (whole : r.mark = .whole k) :
    bonus (update t r).counts r.kind < bonus t.counts r.kind := by
  rw [update, if_neg freshId, whole]
  change bonus (add t.counts r.kind k) r.kind < _
  unfold bonus
  rw [nextTotal]
  have h := totalPos t.counts r.kind
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)

theorem startTotal (a : Kind) : total seed a = 10 := by
  simp [total,Counts.params,← Rat.cast_sum,seedTotal,settings]

theorem startBonus (a : Kind) : bonus seed a = 3/20 := by
  rw [bonus,startTotal]
  norm_num

theorem limit (c : ℕ → Counts) (a : Kind)
    (step : ∀ n, ∃ k, c (n+1) = add (c n) a k) :
    Tendsto (fun n => bonus (c n) a) atTop (nhds 0) := by
  have totals (n : ℕ) : total (c n) a = total (c 0) a + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨k,h⟩ := step n
      rw [h,nextTotal,ih,Nat.cast_succ,add_assoc]
  rw [show (fun n => bonus (c n) a) = (fun n : ℕ => 3 / (2 * (total (c 0) a + n))) by
    funext n
    rw [bonus,totals]]
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact tendsto_const_nhds.div_atTop
    ((tendsto_atTop_add_const_left _ (total (c 0) a) h).const_mul_atTop (by norm_num))

/-- A missing measurement cannot be treated as a cost observation.
The flag is a condition for a forecast, not an outcome of the trial. -/
def credit (c : Counts) (a : Kind) (measured : Bool) (k : CostBucket) :=
  if measured then W c a k else 0

def kind (work back : Kind) : Probe → Kind
  | .probed => work
  | .notProbed => back

def probe : SliceAction → Probe
  | .attempt => .probed
  | .returnToOperator => .notProbed

def base (c : Counts) (work back : Kind) (b : ℚ) (C : DeclaredPreference) :=
  direct (forecast c work) (forecast c back) b C

/-- The fixed instrument contributes the old trial's zero. Every verdict
at a given cost uses the same cost weight, including the no-reading case. -/
def trial (c : Counts) (work back : Kind) (b : ℚ) (C : DeclaredPreference)
    (measured : Kind → Bool) : Trial SliceState SliceObservation SliceAction 1 :=
  {base c work back b C with
    novelty := fun o s => (base c work back b C).novelty o s +
      credit c (kind work back s.2) (measured (kind work back s.2)) o.2
    novelty_nonneg := by
      intro o s
      apply add_nonneg ((base c work back b C).novelty_nonneg _ _)
      unfold credit
      split
      · exact nonnegative _ _ _
      · exact le_rfl}

theorem known (c : Counts) (work back : Kind) (b : ℚ) (C : DeclaredPreference)
    (s : SliceState) :
    ∑ o, (base c work back b C).gen.model.A s o * (base c work back b C).novelty o s = 0 := by
  simp [base,noNovelty]

theorem costMarginal (c : Counts) (work back : Kind) (b : ℚ) (C : DeclaredPreference)
    (s : SliceState) (k : CostBucket) :
    ∑ v : Option ObservationValue, (base c work back b C).gen.model.A s (v,k) =
      (forecast c (kind work back s.2)).mass k := by
  rw [show (Finset.univ : Finset (Option ObservationValue)) =
    {none, some .passingWitness, some .recordedMismatch} by decide]
  rcases s with ⟨truth,p⟩
  cases truth <;> cases p <;>
    simp [base,direct,LifecycleTurnModel.trial,LifecycleTurnModel.generativeModel,
      LifecycleTurnModel.forwardModel,LifecycleTurnModel.likelihood,
      LifecycleTurn.adapterLikelihood,LifecycleTurn.instrumentLikelihood,kind] <;> ring

def value (c : Counts) (a : Kind) (measured : Bool) :=
  if measured then bonus c a else 0

theorem atState (c : Counts) (work back : Kind) (b : ℚ) (C : DeclaredPreference)
    (measured : Kind → Bool) (s : SliceState) :
    let x := trial c work back b C measured
    ∑ o, x.gen.model.A s o * x.novelty o s =
      value c (kind work back s.2) (measured (kind work back s.2)) := by
  dsimp only [trial]
  simp only [mul_add,Finset.sum_add_distrib,known,zero_add]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [← Finset.sum_mul,costMarginal]
  unfold credit value
  split
  · exact average _ _
  · simp

theorem afterAction (c : Counts) (work back : Kind) (b : ℚ) (C : DeclaredPreference)
    (measured : Kind → Bool) (u : SliceAction) :
    let x := trial c work back b C measured
    x.noveltyStep x.gen.model (fun _ => u) 1 =
      value c (kind work back (probe u)) (measured (kind work back (probe u))) := by
  let x := trial c work back b C measured
  let z := kind work back (probe u)
  change ∑ s, rolloutState x.gen.model (fun _ => u) 1 s *
    (∑ o, x.gen.model.A s o * x.novelty o s) = value c z (measured z)
  rw [← one_mul (value c z (measured z)), ← rolloutState_sum x.gen.model (fun _ => u) 1,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : s.2 = probe u
  · rw [show (∑ o, x.gen.model.A s o * x.novelty o s) = _ from
      atState c work back b C measured s,h]
  · have zero : rolloutState x.gen.model (fun _ => u) 1 s = 0 := by
      rw [rolloutState_succ]
      apply Finset.sum_eq_zero
      intro t _
      have ne : s ≠ (t.1,probe u) := fun eq => h (congrArg Prod.snd eq)
      change LifecycleTurnModel.transition u t s * _ = 0
      cases u <;> simp [LifecycleTurnModel.transition,probe] at ne ⊢ <;> simp [ne]
    rw [zero,zero_mul,zero_mul]

theorem initialBelief (c : Counts) (work back : Kind) (b : ℚ) (C : DeclaredPreference)
    (u : SliceAction) :
    let x := base c work back b C
    x.beliefUnder LifecycleFirstStep.obs (fun _ => u) 0 =
      some (initialBeliefAsBelief x.gen.model) := by
  have h := LifecycleTurnEFE.step_zero_belief_eq_initial provisional.instrument
    (forecast c work).mass (forecast c back).mass
    (forecast c work).nonneg (forecast c work).sum_one
    (forecast c back).nonneg (forecast c back).sum_one (max 0 (min 1 b))
    (le_max_left _ _) (max_le zero_le_one (min_le_left _ _)) C .low (positive _ _ _)
  dsimp only
  rw [Trial.beliefUnder_zero _ _ _ attemptPolicy]
  exact h

theorem shift (c : Counts) (work back : Kind) (b : ℚ) (C : DeclaredPreference)
    (measured : Kind → Bool) (u : SliceAction) :
    let x := trial c work back b C measured
    let y := base c work back b C
    let a := kind work back (probe u)
    x.expectedFreeEnergy LifecycleFirstStep.obs (fun _ => u) 0 =
      y.expectedFreeEnergy LifecycleFirstStep.obs (fun _ => u) 0 -
        ↑(value c a (measured a)) := by
  let x := trial c work back b C measured
  let y := base c work back b C
  let a := kind work back (probe u)
  change x.expectedFreeEnergy _ _ _ = y.expectedFreeEnergy _ _ _ - ↑(value c a (measured a))
  have eq : x.beliefUnder LifecycleFirstStep.obs (fun _ => u) 0 =
      y.beliefUnder LifecycleFirstStep.obs (fun _ => u) 0 := rfl
  rw [Trial.expectedFreeEnergy,Trial.expectedFreeEnergy,eq,initialBelief]
  have zero : y.noveltyFrom (initialBeliefAsBelief y.gen.model) (fun _ => u) 0 (by decide) = 0 := by
    simp [Trial.noveltyFrom,Trial.noveltyStep,y,base,noNovelty]
  have add : x.noveltyFrom (initialBeliefAsBelief y.gen.model) (fun _ => u) 0 (by decide) =
      value c a (measured a) := by
    simp only [Trial.noveltyFrom,Nat.sub_zero,Fin.sum_univ_one,Fin.val_zero]
    exact afterAction c work back b C measured u
  dsimp only
  rw [dif_pos (show 0 < 1 by decide),dif_pos (show 0 < 1 by decide)]
  rw [add,zero,EReal.coe_zero,sub_zero]
  rfl

/-- The default is the comparison conditional on whole measurements.
Use false for a kind without a known measurement. -/
def scoreWith (c : Counts) (a : Kind) (b : ℚ) (u : SliceAction)
    (C : DeclaredPreference := provisional.preference) (measured : Kind → Bool := fun _ => true) :=
  (trial c a (if u = .attempt then .stop else a) b C measured).expectedFreeEnergy
    LifecycleFirstStep.obs (fun _ => u) 0

theorem price (c : Counts) (a : Kind) (b : ℚ) (u : SliceAction)
    (C : DeclaredPreference) (measured : Kind → Bool) :
    scoreWith c a b u C measured = score c a b u C - ↑(value c a (measured a)) := by
  cases u <;> exact shift _ _ _ _ _ _ _

theorem noMeasurement (c : Counts) (a : Kind) (b : ℚ) (u : SliceAction)
    (C : DeclaredPreference) (measured : Kind → Bool) (h : measured a = false) :
    scoreWith c a b u C measured = score c a b u C := by
  rw [price,h]
  simp [value]

def winsWith (c : Counts) (b : ℚ) (C : DeclaredPreference := provisional.preference) :=
  scoreWith c .attemptFill b .attempt C < scoreWith c .stop provisional.adequacy .returnToOperator C

theorem sameStart (a d : Kind) (b e : ℚ) (u v : SliceAction) (C : DeclaredPreference) :
    scoreWith seed a b u C < scoreWith seed d e v C ↔ score seed a b u C < score seed d e v C := by
  rw [price,price]
  simp only [value,if_true,startBonus,sub_eq_add_neg,← EReal.coe_neg,lt_iff_not_ge,shiftOrder]

theorem startTies (a d : Kind) (b e : ℚ) (u v : SliceAction) (C : DeclaredPreference) :
    scoreWith seed a b u C = scoreWith seed d e v C ↔ score seed a b u C = score seed d e v C := by
  simp only [le_antisymm_iff,← not_lt,sameStart]

theorem startChoice (b : ℚ) (C : DeclaredPreference) : winsWith seed b C ↔ wins seed b C :=
  sameStart _ _ _ _ _ _ _

/-- The fixed cost comparison of LifecycleClick.retryScore, stated here
for the same direct trial without importing the click. -/
def retryG : ℝ := 9/50 * Real.log (297/400) + 41/50 * Real.log (1353/50) -
  (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))

theorem retryScore : (fixedDirect (1/10)).expectedFreeEnergy LifecycleFirstStep.obs attemptPolicy 0 = ↑retryG := by
  unfold fixedDirect LifecycleFirstStep.base LifecycleFirstStep.obs
  rw [attempt_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional, LifecycleHoleAttemptCost.lowPoint])]
  simp only [attempt_stepAmbiguity_closed, stepRisk, attempt_predictedOutcome]
  rw [if_neg (by rintro ⟨o, _, h⟩; exact (LifecycleHoleChoice.prefPos o).ne' h)]
  simp (disch := decide) [retryG, attemptPrediction, M, LifecycleTurnModel.forwardModel, rowEntropy,
    LifecycleTurnModel.likelihood, LifecycleTurn.adapterLikelihood, LifecycleTurn.instrumentLikelihood, provisional,
    LifecycleHoleAttemptCost.lowPoint, LifecycleTurn.Examples.instrument, LifecycleHoleChoice.pref_eq,
    LifecycleHoleAttemptModel.provisionalPreference, LifecycleHoleAttemptModel.passWeight,
    LifecycleHoleAttemptModel.failedWeight, LifecycleHoleAttemptModel.expensiveFactor, Fintype.sum_prod_type, Finset.sum_insert,
    show (Finset.univ : Finset SliceState) =
      {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide,
    show (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} by decide,
    show (Finset.univ : Finset CostBucket) = {.low,.medium,.high,.overBudget} by decide]
  norm_num
  norm_cast
  rw [Real.log_div (show (1:ℝ) ≠ 0 by norm_num) (show (10:ℝ) ≠ 0 by norm_num), Real.log_one]
  ring


theorem retry (c : Counts) :
    score c .attemptFill (1/10) .attempt = ↑(retryG + extra (forecast c .attemptFill)) := by
  rw [attemptCost,retryScore,← EReal.coe_add]

theorem stop (c : Counts) :
    score c .stop provisional.adequacy .returnToOperator =
      ↑(LifecycleFirstStep.stopG + extra (forecast c .stop)) :=
  returnShift _ _ (positive _ _ _) _

theorem compared (c : Counts) :
    wins c (1/10) ↔ retryG + extra (forecast c .attemptFill) <
      LifecycleFirstStep.stopG + extra (forecast c .stop) := by
  rw [wins,retry,stop,EReal.coe_lt_coe_iff]

theorem comparedWith (c : Counts) :
    winsWith c (1/10) ↔ retryG + extra (forecast c .attemptFill) - bonus c .attemptFill <
      LifecycleFirstStep.stopG + extra (forecast c .stop) - bonus c .stop := by
  rw [winsWith,price,price,retry,stop,← EReal.coe_sub,← EReal.coe_sub,EReal.coe_lt_coe_iff]
  rfl

theorem logNear (x y : ℝ) (eq : (1+y)/(1-y) = x) (small : |y| < 1) :
    |1/2 * Real.log x - (y + y^3/3 + y^5/5)| ≤ |y|^7 / (1-y^2) := by
  have h := Real.sum_range_sub_log_div_le small 3
  rw [eq] at h
  norm_num [Finset.sum_range_succ] at h
  exact h

theorem gap : 17/100 < retryG - LifecycleFirstStep.stopG ∧
    retryG - LifecycleFirstStep.stopG < 18/100 := by
  have h₁ := abs_le.mp (logNear (9/10) (-1/19) (by norm_num) (by norm_num))
  have h₂ := abs_le.mp (logNear (5/4) (1/9) (by norm_num) (by norm_num))
  have h₃ := abs_le.mp (logNear (41/25) (8/33) (by norm_num) (by norm_num))
  norm_num at h₁ h₂ h₃
  unfold retryG LifecycleFirstStep.stopG
  rw [show (297/400 : ℝ) = (33/2)*(9/10)*(1/10)/2 by norm_num,
      show (1353/50 : ℝ) = (33/2)*(41/25) by norm_num,
      show (1/10 : ℝ) = 1/((5/4)*2^3) by norm_num]
  rw [Real.log_div (show (33/2:ℝ)*(9/10)*(1/((5/4)*2^3)) ≠ 0 by norm_num)
    (show (2:ℝ) ≠ 0 by norm_num)]
  repeat rw [Real.log_mul (by norm_num) (by norm_num)]
  rw [Real.log_div (show (1:ℝ) ≠ 0 by norm_num) (show (5/4:ℝ)*2^3 ≠ 0 by norm_num),
      Real.log_one,Real.log_mul (show (5/4:ℝ) ≠ 0 by norm_num) (show (2:ℝ)^3 ≠ 0 by norm_num),
      Real.log_pow]
  constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]

theorem floorTotal (rs : List Receipt) (a : Kind) :
    10 ≤ total (carry initial rs).counts a := by
  rw [← startTotal a]
  apply Finset.sum_le_sum
  intro k _
  simp only [Counts.params,countsAfter,initial,Rat.cast_add]
  exact le_add_of_nonneg_right (by positivity)

theorem bound (rs : List Receipt) (a : Kind) (m : Bool) :
    0 ≤ value (carry initial rs).counts a m ∧ value (carry initial rs).counts a m ≤ 3/20 := by
  cases m
  · norm_num [value]
  · simp only [value,if_true,bonus]
    have h := floorTotal rs a
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      linarith

/-- On the fixed costs, even measuring only the retry cannot reverse
the order. The gap here is the one at the provisional preference. -/
theorem bonusOnly (rs : List Receipt) (m n : Bool) :
    LifecycleFirstStep.stopG - value (carry initial rs).counts .stop m <
      retryG - value (carry initial rs).counts .attemptFill n := by
  linarith [gap.1,(bound rs .stop m).1,(bound rs .attemptFill n).2]

theorem noRetry (rs : List Receipt)
    (h : extra (forecast (carry initial rs).counts .stop) = Real.log 2 / 42) :
    ¬ winsWith (carry initial rs).counts (1/10) := by
  rw [comparedWith,h]
  have low := (extraBound (forecast (carry initial rs).counts .attemptFill)).1
  have work := (bound rs .attemptFill true).2
  have back := (bound rs .stop true).1
  simp only [value,if_true] at work back
  linarith [gap.1,Real.log_two_lt_d9]


namespace Example

def highStop (id : String) : Receipt := ⟨id,.stop,.whole .high⟩
def three := (carry initial (["one","two","three"].map highStop)).counts
def four := (carry initial (["one","two","three","four"].map highStop)).counts

theorem numbers :
    bonus three .attemptFill = 3/20 ∧ bonus three .stop = 3/26 ∧
    bonus four .attemptFill = 3/20 ∧ bonus four .stop = 3/28 ∧
    extra (forecast three .attemptFill) = Real.log 2 / 42 ∧
    extra (forecast three .stop) = 68/273 * Real.log 2 ∧
    extra (forecast four .attemptFill) = Real.log 2 / 42 ∧
    extra (forecast four .stop) = 89/294 * Real.log 2 := by
  have sums : (∑ k, three.conc k .attemptFill) = 10 ∧ (∑ k, three.conc k .stop) = 13 ∧
      (∑ k, four.conc k .attemptFill) = 10 ∧ (∑ k, four.conc k .stop) = 14 := by
    decide +kernel
  have masses : (forecast three .attemptFill).mass .high + (forecast three .attemptFill).mass .overBudget = 1/42 ∧
      (forecast three .stop).mass .high + (forecast three .stop).mass .overBudget = 68/273 ∧
      (forecast four .attemptFill).mass .high + (forecast four .attemptFill).mass .overBudget = 1/42 ∧
      (forecast four .stop).mass .high + (forecast four .stop).mass .overBudget = 89/294 := by
    decide +kernel
  obtain ⟨a,b,c,d⟩ := sums
  obtain ⟨e,f,g,h⟩ := masses
  simp only [bonus,total,Counts.params,extra,← Rat.cast_sum,← Rat.cast_add,a,b,c,d,e,f,g,h]
  norm_num
  ring

/-- Distinct whole receipts from stops elsewhere. The retry has a fresh
revision. The comparison is local to the hole, with the preference fixed. -/
theorem changes : ¬ wins three (1/10) ∧ winsWith three (1/10) := by
  rw [compared,comparedWith]
  obtain ⟨a,b,_,_,d,e,_⟩ := numbers
  rw [a,b,d,e]
  constructor <;> linarith [gap.1,gap.2,Real.log_two_lt_d9,Real.log_two_gt_d9]

theorem agreesAgain : wins four (1/10) ∧ winsWith four (1/10) := by
  rw [compared,comparedWith]
  obtain ⟨_,_,a,b,_,_,d,e⟩ := numbers
  rw [a,b,d,e]
  constructor <;> linarith [gap.2,Real.log_two_gt_d9]

end Example
end
end DarkTower.WarMachine.LifecycleCostNovelty
