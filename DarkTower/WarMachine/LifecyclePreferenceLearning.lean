import DarkTower.WarMachine.SelectionFeasibilityCore
import DarkTower.AIF.DirichletLearning
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
Joe, 2026-12-27: "learned C was #2, just to add, I have been cautioned that this usually means that the machine would come to prefer what it observes, and I have said, I will deal with this when it becomes a problem."

One pair of tables for the machine. The c column of KindCounts.learn at
unit rate and a point observation is DirichletLearning.step with a single
state of mass one. Read it as KindCounts.preference and
Concentrations.preference do. A receipt identifies an observation within
its table. The click supplies a classified ending once at close, and a
SliceObservation after each move that has one. This file gives the update,
not a new classification of click endings. Drift is for the record only.
-/
namespace DarkTower.WarMachine.LifecyclePreferenceLearning
open DarkTower.AIF.Carriers DarkTower.AIF.DirichletLearning CascadeEFE CTauClassPreference
open LifecycleTurnModel (SliceObservation DeclaredPreference)
open LifecycleTurn (ObservationValue CostBucket)
open scoped Classical
noncomputable section

/-- Provisional starting strength, ruling 28(b). -/
def strength : ℝ := 10

abbrev Counts (O : Type) := DirichletParams O Unit
variable {O R : Type} [Fintype O] [Nonempty O]
local instance : Nonempty EndingClass := ⟨.focused⟩
local instance : Nonempty SliceObservation := ⟨(none,.low)⟩

def start (p : O → ℝ) (hp : ∀ o, 0 < p o) : Counts O :=
  ⟨fun o _ => strength * p o, fun o => fun _ => mul_pos (by norm_num [strength]) (hp o)⟩

def total (c : Counts O) := ∑ o, c.conc o ()
theorem totalPos (c : Counts O) : 0 < total c :=
  Finset.sum_pos (fun o _ => c.pos o ()) Finset.univ_nonempty

def mass (c : Counts O) (o : O) := c.conc o () / total c
theorem positive (c : Counts O) (o : O) : 0 < mass c o :=
  div_pos (c.pos o ()) (totalPos c)

theorem normalized (c : Counts O) : ∑ o, mass c o = 1 := by
  unfold mass
  rw [← Finset.sum_div]
  exact div_self (totalPos c).ne'

omit [Nonempty O] in
theorem initial (p : O → ℝ) (hp : ∀ o, 0 < p o) (sum : ∑ o, p o = 1) :
    total (start p hp) = strength ∧ mass (start p hp) = p := by
  have t : total (start p hp) = strength := by simp [total,start,← Finset.mul_sum,sum]
  refine ⟨t,funext fun o => ?_⟩
  rw [mass,t]
  exact mul_div_cancel_left₀ _ (by norm_num [strength])

def tick (o : O) : (O → ℝ) × (Unit → ℝ) := (fun x => if x = o then 1 else 0, fun _ => 1)
def add (c : Counts O) (o : O) : Counts O :=
  step c (tick o) (by intro x; simp [tick]; split <;> norm_num) (fun _ => zero_le_one)

omit [Fintype O] [Nonempty O] in
theorem one (c : Counts O) (o x : O) :
    (add c o).conc x () = c.conc x () + (if x = o then 1 else 0) := by
  simp [add,step,tick]

omit [Nonempty O] in
theorem next (c : Counts O) (o : O) : total (add c o) = total c + 1 := by
  simp [total,one,Finset.sum_add_distrib]

omit [Fintype O] [Nonempty O] in
/-- The same outer products as DirichletLearning.accumulate. -/
theorem accumulated (c : Counts O) (xs : List O) (h : TrialNonneg (xs.map tick)) :
    xs.foldl add c = accumulate c (xs.map tick) h := by
  induction xs generalizing c with
  | nil => rfl
  | cons o xs ih =>
    simp only [List.map_cons,accumulate_cons,List.foldl_cons]
    exact ih (add c o) _

/-- The signed change for every cell and the very same KL sum as risk,
with the current table as the predicted distribution. -/
structure Drift (O : Type) where
  change : O → ℝ
  distance : ℝ

def drift (base c : Counts O) : Drift O :=
  ⟨fun o => mass c o - mass base o, ∑ o, klTerm (mass c o) (mass base o)⟩

theorem zero (base : Counts O) : drift base base = ⟨fun _ => 0,0⟩ := by
  simp [drift,klTerm,div_self (positive base _).ne']

omit [Nonempty O] in
theorem check (base c : Counts O) (r : Drift O) :
    r = drift base c ↔ (∀ o, r.change o = mass c o - mass base o) ∧
      r.distance = ∑ o, klTerm (mass c o) (mass base o) := by
  cases r
  simp [drift,funext_iff]

theorem nonnegative (base c : Counts O) : 0 ≤ (drift base c).distance := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun o _ =>
    klTerm_lower (positive c o).le (positive base o).le (fun _ => positive base o)
  rw [Finset.sum_sub_distrib,normalized,normalized,sub_self] at h
  exact h

structure Table (R O : Type) where
  counts : Counts O
  seen : Finset R
  history : List (Drift O)

def ready (c : Counts O) : Table R O := ⟨c,∅,[]⟩

/-- A missing observation leaves the table alone. An already counted
receipt has no second contribution, including across a cut in the list. -/
def update (base : Counts O) (s : Table R O) : Option (R × O) → Table R O
  | none => s
  | some (id,o) =>
    if id ∈ s.seen then s else
    let c := add s.counts o
    ⟨c,insert id s.seen,s.history ++ [drift base c]⟩

omit [Nonempty O] in
theorem recorded (base : Counts O) (s : Table R O) (id : R) (o : O) (h : id ∉ s.seen) :
    let t := update base s (some (id,o))
    t.counts = add s.counts o ∧ t.history = s.history ++ [drift base t.counts] ∧ id ∈ t.seen := by
  simp [update,h]

omit [Nonempty O] in
theorem once (base : Counts O) (s : Table R O) (id : R) (o : O)
    (xs : List (Option (R × O))) (v : O) :
    let t := xs.foldl (update base) (update base s (some (id,o)))
    update base t (some (id,v)) = t := by
  have keep (s : Table R O) (h : id ∈ s.seen) : id ∈ (xs.foldl (update base) s).seen := by
    induction xs generalizing s with
    | nil => exact h
    | cons x xs ih =>
      apply ih
      rcases x with _|⟨j,w⟩
      · exact h
      · simp only [update]; split <;> simp [h]
  have h : id ∈ (update base s (some (id,o))).seen := by
    simp only [update]; split <;> simp_all
  dsimp only
  rw [update,if_pos (keep _ h)]

omit [Nonempty O] in
theorem cut (base : Counts O) (s : Table R O) (xs ys : List (Option (R × O))) :
    (xs ++ ys).foldl (update base) s = ys.foldl (update base) (xs.foldl (update base) s) :=
  List.foldl_append

def readings (seen : Finset R) : List (Option (R × O)) → List O
  | [] => []
  | none :: xs => readings seen xs
  | some (id,o) :: xs =>
    if id ∈ seen then readings seen xs else o :: readings (insert id seen) xs

omit [Nonempty O] in
theorem counts (base : Counts O) (s : Table R O) (xs : List (Option (R × O))) (x : O) :
    (xs.foldl (update base) s).counts.conc x () =
      s.counts.conc x () + ((readings s.seen xs).map fun o => if x = o then (1:ℝ) else 0).sum := by
  induction xs generalizing s with
  | nil => simp [readings]
  | cons e xs ih =>
    rw [List.foldl_cons,ih]
    rcases e with _|⟨id,o⟩
    · rfl
    · by_cases h : id ∈ s.seen
      · simp [readings,update,h]
      · simp [readings,update,h,one,add_assoc]

def upper := start SelectionFeasibility.mass SelectionFeasibility.massPos
def lower := start LifecycleHoleChoice.pref LifecycleHoleChoice.prefPos

def preference (c : Counts EndingClass) : Fin 1 → ProbabilityKernel Unit EndingClass :=
  fun _ => finiteKernel (fun _ => mass c) (fun _ o => (positive c o).le) (fun _ => normalized c)

def hole (c : Counts SliceObservation) : DeclaredPreference :=
  ⟨LifecycleFirstStep.Defaults.provisional.preference.owner,fun _ => mass c,fun _ o => (positive c o).le⟩

theorem upperStart : total upper = strength ∧ preference upper = SelectionFeasibility.preference := by
  have h := initial _ SelectionFeasibility.massPos
    (kernel_sum (SelectionFeasibility.preference 0) ())
  refine ⟨h.1,?_⟩
  funext t
  simp only [preference,SelectionFeasibility.preference,upper,h.2]

theorem lowerStart : total lower = strength ∧ hole lower = LifecycleFirstStep.Defaults.provisional.preference := by
  have h := initial _ LifecycleHoleChoice.prefPos LifecycleHoleChoice.prefSum
  refine ⟨h.1,?_⟩
  simp only [hole,lower,h.2]
  rfl

theorem sameScores (p q : ℝ) (e : EndingClass) (b : Bool) (n : ℕ)
    (f : R20Step.Target → SelectionGOverCascades.SelectionFacts) (d : LifecycleFirstStep.Defaults) :
    SelectionFeasibility.score (preference upper) p q e b n =
      SelectionFeasibility.score SelectionFeasibility.preference p q e b n ∧
    SelectionLiveInputs.stopScore f 1 (preference upper) = .ok SelectionFeasibility.stop ∧
    LifecycleFirstStep.base {d with preference := hole lower} =
      LifecycleFirstStep.base {d with preference := LifecycleFirstStep.Defaults.provisional.preference} := by
  rw [upperStart.2,lowerStart.2]
  exact ⟨rfl,(SelectionFeasibility.stops f).1,rfl⟩

structure Machine (R : Type) where
  selection : Table R EndingClass
  moves : Table R SliceObservation

def machine : Machine R := ⟨ready upper,ready lower⟩
def move (m : Machine R) (o : Option (R × SliceObservation)) : Machine R :=
  {m with moves := update lower m.moves o}
def close (m : Machine R) (o : Option (R × EndingClass)) : Machine R :=
  {m with selection := update upper m.selection o}
def click (m : Machine R) (xs : List (Option (R × SliceObservation))) (o : Option (R × EndingClass)) :=
  close (xs.foldl move m) o

theorem timing (m : Machine R) (xs : List (Option (R × SliceObservation))) (o : Option (R × EndingClass)) :
    (click m xs o).moves = xs.foldl (update lower) m.moves ∧
    (click m xs o).selection = update upper m.selection o := by
  induction xs generalizing m with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih => exact ih (move m x)

/-- Repeated observations here mean distinct receipts. -/
def times (c : Counts O) (z : O) (k : ℕ) := (List.replicate k z).foldl add c

omit [Nonempty O] in
theorem repeated (c : Counts O) (z : O) (k : ℕ) (x : O) :
    (times c z k).conc x () = c.conc x () + (if x = z then (k:ℝ) else 0) ∧
    total (times c z k) = total c + k := by
  induction k generalizing c with
  | zero => simp [times]
  | succ k ih =>
    simp only [times,List.replicate_succ,List.foldl_cons]
    have h := ih (add c z)
    unfold times at h
    rw [h.1,h.2,one,next]
    split <;> push_cast <;> constructor <;> ring

omit [Nonempty O] in
theorem learned (c : Counts O) (z : O) (k : ℕ) (x : O) :
    mass (times c z k) x = (c.conc x () + (if x = z then (k:ℝ) else 0)) / (total c + k) := by
  rw [mass,(repeated c z k x).1,(repeated c z k x).2]

theorem reversal :
    mass (times upper .stopTheLine 1) .stopTheLine < mass (times upper .stopTheLine 1) .notYetEvaluated ∧
    ∀ k : ℕ, 2 ≤ k → mass (times upper .stopTheLine k) .notYetEvaluated <
      mass (times upper .stopTheLine k) .stopTheLine := by
  simp only [learned,upperStart.1]
  simp [upper,start,SelectionFeasibility.mass,SelectionFeasibility.scale,
    SelectionFeasibility.nowhere,SelectionBenefitScore.pref,CascadeCoApplyG.classKernel,
    classPreference,terminalPreference,strength]
  constructor
  · norm_num
  · intro k hk
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith [show (2:ℝ) ≤ k by exact_mod_cast hk]

namespace Example
open LifecycleTurnEFE DarkTower.AIF.PolicyHorizon
open LifecycleFirstStep (Defaults base obs)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleHoleAttemptCost (lowPoint)

def mission (z : EndingClass) (k : ℕ) (p : ℝ) :=
  SelectionLumped.value (SelectionFeasibility.score (preference (times upper z k))
    p (3/5) .notYetEvaluated true 1)

def stop (z : EndingClass) (k : ℕ) :=
  -Real.log (mass (times upper z k) .notYetEvaluated)

theorem stopScore (z : EndingClass) (k : ℕ) (f : R20Step.Target → SelectionGOverCascades.SelectionFacts) :
    SelectionLiveInputs.stopScore f 1 (preference (times upper z k)) = .ok (stop z k) := by
  rw [SelectionLiveInputs.stopOne,if_pos (show 0 < (preference (times upper z k) 0).mass () .notYetEvaluated from positive _ _)]
  rfl

theorem missionScore (z : EndingClass) (k : ℕ) (p : ℝ) (hp : 0 < p) (hi : p < 1) :
    mission z k p =
      p * (3/5) * Real.log (p * (3/5) / mass (times upper z k) .notYetEvaluated) +
      p * (2/5) * Real.log (p * (2/5) / mass (times upper z k) .unrelated) +
      (1-p) * Real.log ((1-p) / mass (times upper z k) .stopTheLine) - 1/4 := by
  have a : 0 < p * (3/5) := by positivity
  have b : 0 < p * (2/5) := by positivity
  simp (disch := decide) [mission,SelectionFeasibility.score,SelectionLumped.evaluate,
    SelectionLumped.termsOf,SelectionLumped.assess,SelectionLumped.value,Except.toOption,
    preference,finiteKernel,positive,SelectionFeasibility.endings,SelectionFeasibility.forecast,
    SelectionFeasibility.mix,SelectionLumped.predictMass,klTerm,a.ne',b.ne', (sub_pos.mpr hi).ne',
    show 1-(3:ℝ)/5 = 2/5 by norm_num]
  ring

def mismatch : SliceObservation := (some .recordedMismatch,.low)
def passed : SliceObservation := (some .passingWitness,.low)
def idle : SliceObservation := (none,.low)
def trial (k : ℕ) := base { provisional with
  adequacy := 1/10, lo := by norm_num, hi := by norm_num
  preference := hole (times lower mismatch k) }

def retry (k : ℕ) :=
  9/50 * Real.log ((9/50) / mass (times lower mismatch k) passed) +
  41/50 * Real.log ((41/50) / mass (times lower mismatch k) mismatch) -
  (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))

def wait (k : ℕ) := -Real.log (mass (times lower mismatch k) idle)

theorem directScores (k : ℕ) :
    (trial k).expectedFreeEnergy obs attemptPolicy 0 = ↑(retry k) ∧
    (trial k).expectedFreeEnergy obs returnPolicy 0 = ↑(wait k) := by
  unfold trial base obs
  rw [attempt_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional,lowPoint]),
    return_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional,lowPoint])]
  simp only [attempt_stepAmbiguity_eq_entropies,return_stepAmbiguity_eq_costEntropy,stepRisk,
    attempt_predictedOutcome,return_predictedOutcome]
  rw [if_neg (by rintro ⟨o,_,h⟩; exact (positive _ o).ne' h),
      if_neg (by rintro ⟨o,_,h⟩; exact (positive _ o).ne' h)]
  simp (disch := decide) [attemptPrediction,returnPrediction,LifecycleTurnModel.likelihood,
    LifecycleTurn.adapterLikelihood,LifecycleTurn.instrumentLikelihood,provisional,lowPoint,
    LifecycleTurn.Examples.instrument,hole, massEntropy,instrumentEntropy,Real.binEntropy,
    Fintype.sum_prod_type,Finset.sum_insert, retry,wait,passed,mismatch,idle,
    show (Finset.univ : Finset LifecycleTurnModel.SliceState) =
      {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide,
    show (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} by decide,
    show (Finset.univ : Finset CostBucket) = {.low,.medium,.high,.overBudget} by decide]
  norm_num
  rw [show (10:ℝ)/9 = (9/10)⁻¹ by norm_num,Real.log_inv,Real.log_div one_ne_zero (by norm_num),
    Real.log_one]
  norm_num
  norm_cast
  ring


/-- The change to a log ratio shared by the two trials. -/
theorem shifted (c : Counts O) (z x : O) (k : ℕ) {a : ℝ} (ha : 0 < a) :
    Real.log (a / mass (times c z k) x) = Real.log (a / mass c x) +
      Real.log ((total c + k) / total c) -
      (if x = z then Real.log ((c.conc x () + k) / c.conc x ()) else 0) := by
  have t := totalPos c
  have p := c.pos x ()
  have t' : 0 < total c + k := by positivity
  have p' : 0 < c.conc x () + k := by positivity
  rw [learned,mass]
  split
  · rw [Real.log_div ha.ne' (div_ne_zero p'.ne' t'.ne'), Real.log_div p'.ne' t'.ne']
    rw [Real.log_div ha.ne' (div_ne_zero p.ne' t.ne'), Real.log_div p.ne' t.ne',
      Real.log_div t'.ne' t.ne', Real.log_div p'.ne' p.ne']
    ring
  · rw [add_zero,Real.log_div ha.ne' (div_ne_zero p.ne' t'.ne'), Real.log_div p.ne' t'.ne']
    rw [Real.log_div ha.ne' (div_ne_zero p.ne' t.ne'), Real.log_div p.ne' t.ne',
      Real.log_div t'.ne' t.ne']
    ring

def growth (k : ℕ) := Real.log ((strength + k)/strength)
def gain (c : Counts O) (x : O) (k : ℕ) := Real.log ((c.conc x () + k) / c.conc x ())

omit [Fintype O] [Nonempty O] in
theorem atZero (c : Counts O) (z : O) : times c z 0 = c := rfl

theorem stopGrowth (z : EndingClass) (k : ℕ) (h : .notYetEvaluated ≠ z) :
    stop z k = stop .stopTheLine 0 + growth k := by
  unfold stop
  rw [atZero, learned, if_neg h, add_zero, upperStart.1, mass, upperStart.1]
  have p := (upper.pos .notYetEvaluated ()).ne'
  have t : 0 < strength := by norm_num [strength]
  have u : 0 < strength + k := by positivity
  rw [Real.log_div p u.ne',Real.log_div p t.ne',growth,Real.log_div u.ne' t.ne']
  ring

theorem rows (k : ℕ) (p : ℝ) (hp : 0 < p) (hi : p < 1) :
    mission .stopTheLine k p = mission .stopTheLine 0 p + growth k -
      (1-p) * gain upper .stopTheLine k ∧
    mission .focused k p = mission .stopTheLine 0 p + growth k ∧
    stop .stopTheLine k = stop .focused k ∧
    stop .stopTheLine k = stop .stopTheLine 0 + growth k := by
  have a : 0 < p * (3/5) := by positivity
  have b : 0 < p * (2/5) := by positivity
  have d := sub_pos.mpr hi
  rw [missionScore _ _ _ hp hi,missionScore _ _ _ hp hi,missionScore _ _ _ hp hi,
    atZero,stopGrowth .stopTheLine k (by decide),stopGrowth .focused k (by decide)]
  rw [shifted _ _ _ _ a,shifted _ _ _ _ b,shifted _ _ _ _ d,
    shifted _ _ _ _ a,shifted _ _ _ _ b,shifted _ _ _ _ d]
  simp [gain,growth,upperStart.1]
  constructor <;> ring

theorem attempts (k : ℕ) :
    retry k = retry 0 + growth k - (41/50)*gain lower mismatch k ∧
    wait k = wait 0 + growth k := by
  unfold retry wait
  rw [atZero,shifted _ _ _ _ (by norm_num : (0:ℝ) < 9/50),
    shifted _ _ _ _ (by norm_num : (0:ℝ) < 41/50), learned, if_neg (by decide : idle ≠ mismatch),
    add_zero,lowerStart.1]
  unfold mass
  rw [lowerStart.1]
  have p := (lower.pos idle ()).ne'
  have t : 0 < strength := by norm_num [strength]
  have u : 0 < strength + k := by positivity
  rw [Real.log_div p u.ne',Real.log_div p t.ne']
  simp [gain,growth,passed,mismatch,Real.log_div,u.ne',t.ne']
  ring


private theorem logBound (x u : ℝ) (j : ℤ) (v : ℝ)
    (hx : x = 2^j * ((1+u)/(1-u))) (hu : |u| < 1)
    (hj : |(j:ℝ)| ≤ 6)
    (hv : |j * (0.6931471805:ℝ) + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v| +
      2 * (|u|^11/(1-u^2)) < 0.00000008) :
    |Real.log x - v| < 0.00000009 := by
  have hz : (1+u)/(1-u) ≠ 0 := div_ne_zero (by linarith [(abs_lt.mp hu).1])
    (by linarith [(abs_lt.mp hu).2])
  rw [hx,Real.log_mul (by positivity) hz,Real.log_zpow]
  have h := Real.sum_range_sub_log_div_le hu 5
  have b : |Real.log 2 - 0.6931471805| ≤ 0.000000001 := by
    rw [abs_le]
    constructor <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
  have d := mul_le_mul hj b (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at d
  rw [abs_le] at d h
  rw [abs_lt]
  have e := le_abs_self ((j:ℝ) * 0.6931471805 + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v)
  have f := neg_le_abs ((j:ℝ) * 0.6931471805 + 2 * (∑ i ∈ Finset.range 5, u^(2*i+1)/(2*i+1)) - v)
  norm_num only [show 2*5+1 = 11 from rfl] at h
  constructor <;> linarith

set_option maxHeartbeats 2000000 in
private theorem components :
    |retry 0 - 2.9758976| < 0.0000005 ∧
    |wait 0 - 2.8033604| < 0.0000005 ∧
    |mission .stopTheLine 0 (2/3) - 1.7312774| < 0.0000005 ∧
    |mission .stopTheLine 0 (2/11) - 3.1233017| < 0.0000005 ∧
    |stop .stopTheLine 0 - 2.0059744| < 0.0000005 ∧
    |growth 1 - 0.0953102| < 0.0000005 ∧
    |gain upper .stopTheLine 1 - 2.1321921| < 0.0000005 ∧
    |gain lower mismatch 1 - 1.4586150| < 0.0000005 ∧
    |growth 3 - 0.2623643| < 0.0000005 ∧
    |gain upper .stopTheLine 3 - 3.1484534| < 0.0000005 ∧
    |gain lower mismatch 3 - 2.3887628| < 0.0000005 ∧
    |growth 5 - 0.4054651| < 0.0000005 ∧
    |gain upper .stopTheLine 5 - 3.6419625| < 0.0000005 ∧
    |gain lower mismatch 5 - 2.8622009| < 0.0000005 ∧
    |growth 10 - 0.6931472| < 0.0000005 ∧
    |gain upper .stopTheLine 10 - 4.3219227| < 0.0000005 ∧
    |gain lower mismatch 10 - 3.5263605| < 0.0000005 := by
  simp only [missionScore _ _ _ (by norm_num : (0:ℝ) < 2/3) (by norm_num),
    missionScore _ _ _ (by norm_num : (0:ℝ) < 2/11) (by norm_num),retry,wait,stop,gain,
    growth,learned,upperStart.1,lowerStart.1]
  norm_num [upper,lower,start,strength,SelectionFeasibility.mass,SelectionFeasibility.scale,
    SelectionFeasibility.nowhere,SelectionBenefitScore.pref,CascadeCoApplyG.classKernel,
    classPreference,terminalPreference,show EndingClass.notYetEvaluated ≠ .stopTheLine by decide,
    show EndingClass.unrelated ≠ .stopTheLine by decide,LifecycleHoleChoice.pref_eq,LifecycleHoleAttemptModel.provisionalPreference,
    LifecycleHoleAttemptModel.passWeight,LifecycleHoleAttemptModel.failedWeight,
    LifecycleHoleAttemptModel.expensiveFactor,passed,mismatch,idle]
  have l0 := logBound (297/400) (-103/697) (0) (-0.297732408) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l1 := logBound (1353/50) (-247/2953) (5) (3.298056623) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l2 := logBound (9/10) (-1/19) (0) (-0.105360516) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l3 := logBound (1/10) (-1/9) (-3) (-2.302585093) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l4 := logBound (2/33) (-1/65) (-4) (-2.803360381) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l5 := logBound (223/75) (-77/523) (2) (1.089683658) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l6 := logBound (446/75) (-77/523) (3) (1.782830838) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l7 := logBound (223/9) (-65/511) (5) (3.209947194) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l8 := logBound (223/275) (-26/249) (0) (-0.209599326) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l9 := logBound (446/275) (-26/249) (1) (0.483547854) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l10 := logBound (669/11) (-35/1373) (6) (4.107888787) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l11 := logBound (30/223) (17/463) (-3) (-2.005974390) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l12 := logBound (11/10) (1/21) (0) (0.095310180) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l13 := logBound (253/30) (13/493) (3) (2.132192107) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l14 := logBound (43/10) (3/83) (2) (1.458615023) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l15 := logBound (13/10) (3/23) (0) (0.262364264) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l16 := logBound (233/10) (-87/553) (5) (3.148453361) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l17 := logBound (109/10) (29/189) (3) (2.388762789) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l18 := logBound (3/2) (-1/7) (1) (0.405465108) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l19 := logBound (229/6) (37/421) (5) (3.641962534) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l20 := logBound (35/2) (3/67) (4) (2.862200881) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l21 := logBound (2/1) (0/1) (1) (0.693147181) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l22 := logBound (226/3) (17/209) (6) (4.321922711) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  have l23 := logBound (34/1) (1/33) (5) (3.526360525) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
  simp only [abs_lt] at l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [abs_lt]; constructor <;> linarith only [l0,l1,l2,l3]
  · rw [abs_lt]; constructor <;> linarith only [l4]
  · rw [abs_lt]; constructor <;> linarith only [l5,l6,l7]
  · rw [abs_lt]; constructor <;> linarith only [l8,l9,l10]
  · rw [abs_lt]; constructor <;> linarith only [l11]
  · rw [abs_lt]; constructor <;> linarith only [l12]
  · rw [abs_lt]; constructor <;> linarith only [l13]
  · rw [abs_lt]; constructor <;> linarith only [l14]
  · rw [abs_lt]; constructor <;> linarith only [l15]
  · rw [abs_lt]; constructor <;> linarith only [l16]
  · rw [abs_lt]; constructor <;> linarith only [l17]
  · rw [abs_lt]; constructor <;> linarith only [l18]
  · rw [abs_lt]; constructor <;> linarith only [l19]
  · rw [abs_lt]; constructor <;> linarith only [l20]
  · rw [abs_lt]; constructor <;> linarith only [l21]
  · rw [abs_lt]; constructor <;> linarith only [l22]
  · rw [abs_lt]; constructor <;> linarith only [l23]

structure Row where
  k : ℕ
  fresh : ℝ
  failed : ℝ
  deliveredFresh : ℝ
  deliveredFailed : ℝ
  stopped : ℝ
  again : ℝ
  idleScore : ℝ

def table : List Row := [
  ⟨1,1.115857,1.474091,1.826588,3.218612,2.101285,1.875143,2.898671⟩,
  ⟨3,0.944157,0.809659,1.993642,3.385666,2.268339,1.279476,3.065725⟩,
  ⟨5,0.922755,0.548979,2.136743,3.528767,2.411439,1.034358,3.208825⟩,
  ⟨10,0.983784,0.280330,2.424425,3.816449,2.699122,0.777429,3.496508⟩]

def bounded (r : Row) :=
  |mission .stopTheLine r.k (2/3) - r.fresh| < 0.000003 ∧
  |mission .stopTheLine r.k (2/11) - r.failed| < 0.000003 ∧
  |mission .focused r.k (2/3) - r.deliveredFresh| < 0.000003 ∧
  |mission .focused r.k (2/11) - r.deliveredFailed| < 0.000003 ∧
  |stop .stopTheLine r.k - r.stopped| < 0.000003 ∧
  |retry r.k - r.again| < 0.000003 ∧ |wait r.k - r.idleScore| < 0.000003

set_option maxHeartbeats 2000000 in
theorem numbers : ∀ r ∈ table, bounded r := by
  intro r h
  obtain ⟨a,b,c,d,e,g₁,u₁,l₁,g₃,u₃,l₃,g₅,u₅,l₅,g₁₀,u₁₀,l₁₀⟩ := components
  simp only [abs_lt] at a b c d e g₁ u₁ l₁ g₃ u₃ l₃ g₅ u₅ l₅ g₁₀ u₁₀ l₁₀
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  all_goals
    unfold bounded
    rw [(rows _ _ (by norm_num : (0:ℝ) < 2/3) (by norm_num)).1,
      (rows _ _ (by norm_num : (0:ℝ) < 2/3) (by norm_num)).2.1,
      (rows _ _ (by norm_num : (0:ℝ) < 2/11) (by norm_num)).1,
      (rows _ _ (by norm_num : (0:ℝ) < 2/11) (by norm_num)).2.1,
      (rows _ _ (by norm_num : (0:ℝ) < 2/11) (by norm_num)).2.2.2,
      (attempts _).1,(attempts _).2]
    simp only [abs_lt]
    repeat' constructor
  all_goals first
    | linarith only [a,b,c,d,e,g₁,u₁,l₁]
    | linarith only [a,b,c,d,e,g₃,u₃,l₃]
    | linarith only [a,b,c,d,e,g₅,u₅,l₅]
    | linarith only [a,b,c,d,e,g₁₀,u₁₀,l₁₀]

theorem firstFailure :
    stop .stopTheLine 0 < mission .stopTheLine 0 (2/11) ∧
    mission .stopTheLine 1 (2/11) < stop .stopTheLine 1 ∧
    wait 0 < retry 0 ∧ retry 1 < wait 1 := by
  obtain ⟨a,b,_,d,e,_⟩ := components
  have h := numbers ⟨1,1.115857,1.474091,1.826588,3.218612,2.101285,1.875143,2.898671⟩ (by simp [table])
  simp only [bounded,abs_lt] at h
  simp only [abs_lt] at a b d e
  exact ⟨by linarith,by linarith [h.2.1,h.2.2.2.2.1],by linarith,
    by linarith [h.2.2.2.2.2.1,h.2.2.2.2.2.2]⟩

end Example
end
end DarkTower.WarMachine.LifecyclePreferenceLearning
