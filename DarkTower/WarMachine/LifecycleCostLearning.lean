import DarkTower.WarMachine.LifecycleClick
import DarkTower.AIF.DirichletLearning

/-!
Cost alone, after a move. LifecycleClick.Action.fitRow covers the question
and all the fit judgments in its batch. The frame measures their combined
step. A separate judgment column would need another measured action.
LifecycleClick.channel groups actions for the hole forecast, not for counts.
No verdict or judge reliability is learned here. The table belongs to the
machine. A reading with a missing job is partial, even if its lower
level is known. The other missing readings are unknown.
-/
namespace DarkTower.WarMachine.LifecycleCostLearning
open DarkTower.AIF
open LifecycleTurn (CostBucket ObservationValue)
open LifecycleHoleAttemptCost (CostMass lowPoint costSum)
open LifecycleFirstStep.Defaults (provisional)
open LifecycleTurnModel (SliceAction SliceObservation)
open LifecycleTurnEFE
noncomputable section

/-- LifecycleClick.Action with row and pattern names forgotten. -/
inductive Kind where
  | fitRow | typeHole | writePattern | askSplit | splitBy | attemptFill | stop
  deriving DecidableEq, Fintype

def column : LifecycleClick.Action → Option Kind
  | .fitRow _ => some .fitRow
  | .typeHole .. => some .typeHole
  | .writePattern _ => some .writePattern
  | .askSplit _ => some .askSplit
  | .splitBy .. => some .splitBy
  | .attemptFill _ => some .attemptFill
  | .stop => some .stop
  | .done => none

/-- LifecycleHoleStartRisk.counts uses strength 10 and a floor of 1/8.
Both are provisional. Apply its additive floor to the four cost cells
alone and rescale to keep the total strength, rather than adding strength. -/
def settings : ℚ × ℚ := (10, 1/8)

/-- Rational counts for LifecycleHoleAttemptCost.CostMass. The real
embedding below is the DirichletLearning table. -/
structure Counts where
  conc : CostBucket → Kind → ℚ
  pos : ∀ k a, 0 < conc k a

def Counts.params (c : Counts) : DirichletLearning.DirichletParams CostBucket Kind :=
  ⟨fun k a => c.conc k a, fun k a => by exact_mod_cast c.pos k a⟩

def seed : Counts where
  conc k _ := settings.1 * (settings.1 * provisional.cost.mass k + settings.2) /
    (settings.1 + Fintype.card CostBucket * settings.2)
  pos k _ := by
    have h := provisional.cost.nonneg k
    norm_num [settings, show Fintype.card CostBucket = 4 by decide]
    linarith

theorem seedTotal (a : Kind) : ∑ k, seed.conc k a = settings.1 := by
  simp [seed, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
    provisional.cost.sum_one, settings, show Fintype.card CostBucket = 4 by decide]
  all_goals norm_num

/-- TrialLearning.Concentrations.model_A on the cost column alone. -/
def forecast (c : Counts) (a : Kind) : CostMass where
  mass k := c.conc k a / ∑ j, c.conc j a
  nonneg k := div_nonneg (c.pos k a).le (Finset.sum_nonneg fun j _ => (c.pos j a).le)
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun j _ => c.pos j a) (Finset.univ_nonempty_iff.mpr ⟨CostBucket.low⟩)).ne'

theorem positive (c : Counts) (a : Kind) (k : CostBucket) : 0 < (forecast c a).mass k :=
  div_pos (c.pos k a) (Finset.sum_pos (fun j _ => c.pos j a) (Finset.univ_nonempty_iff.mpr ⟨CostBucket.low⟩))

theorem readColumn (c : Counts) (a : Kind) (k : CostBucket) :
    ((forecast c a).mass k : ℝ) = c.params.conc k a / ∑ j, c.params.conc j a := by
  simp [forecast, Counts.params]

theorem startLaw (a : Kind) (k : CostBucket) :
    (forecast seed a).mass k = if k = .low then 81/84 else 1/84 := by
  change seed.conc k a / (∑ j, seed.conc j a) = _
  rw [seedTotal]
  cases k <;> norm_num [seed, settings, provisional, lowPoint, show Fintype.card CostBucket = 4 by decide] <;> simp <;> norm_num

/-- LifecycleHoleDispatchCarry.succ, projected to the measured level.
The real update is DirichletLearning.step on the two one-hot vectors. -/
def add (c : Counts) (a : Kind) (k : CostBucket) : Counts where
  conc j u := c.conc j u + if j = k ∧ u = a then 1 else 0
  pos j u := add_pos_of_pos_of_nonneg (c.pos j u) (by split <;> norm_num)

theorem addStep (c : Counts) (a : Kind) (k : CostBucket) :
    (add c a k).params = DirichletLearning.step c.params
      (fun j => if j = k then 1 else 0, fun u => if u = a then 1 else 0)
      (by intro j; dsimp; split <;> norm_num) (by intro u; dsimp; split <;> norm_num) := by
  apply DirichletLearning.ext
  intro j u
  by_cases hj : j = k <;> by_cases hu : u = a <;>
    simp [Counts.params, add, DirichletLearning.step, hj, hu]

theorem otherColumn (c : Counts) (a u : Kind) (k : CostBucket) (h : u ≠ a) :
    forecast (add c a k) u = forecast c u := by
  have eq (j : CostBucket) : (add c a k).conc j u = c.conc j u := by simp [add, h]
  unfold forecast
  simp only [eq]

/-- Exactly the measurement made by the frame. An incomplete reading
keeps its lower level but cannot supply an observation. -/
inductive Measurement where
  | whole (level : CostBucket)
  | incomplete (lower : CostBucket)
  | unknown
  deriving DecidableEq

/-- Step identities are supplied by the frame and must be unique across
clicks. The first occurrence controls the update, even if it is unknown. -/
structure Receipt where
  id : String
  kind : Kind
  mark : Measurement

def Receipt.level (r : Receipt) : Option CostBucket :=
  match r.mark with
  | .whole k => some k
  | _ => none

def receiptFor (a : LifecycleClick.Action) (id : String) (level : Option CostBucket) :=
  (column a).map fun kind => Receipt.mk id kind (level.elim .unknown .whole)

structure Table where
  counts : Counts
  seen : Finset String
  unknown : ℕ
  partialCount : ℕ := 0

def initial : Table := ⟨seed, ∅, 0, 0⟩

def update (t : Table) (r : Receipt) : Table :=
  if r.id ∈ t.seen then t else
    let next := {t with seen := insert r.id t.seen}
    match r.mark with
    | .unknown => {next with unknown := t.unknown + 1}
    | .incomplete _ => {next with partialCount := t.partialCount + 1}
    | .whole k => {next with counts := add t.counts r.kind k}

theorem unknownStep (t : Table) (r : Receipt) (h : r.id ∉ t.seen) (e : r.mark = .unknown) :
    (update t r).counts = t.counts ∧ (update t r).unknown = t.unknown + 1 := by
  simp [update, h, e]

theorem partialStep (t : Table) (r : Receipt) (h : r.id ∉ t.seen) (k : CostBucket)
    (e : r.mark = .incomplete k) :
    (update t r).counts = t.counts ∧ (update t r).partialCount = t.partialCount + 1 := by
  simp [update, h, e]

theorem once (t : Table) (r : Receipt) : update (update t r) r = update t r := by
  have seen : r.id ∈ (update t r).seen := by
    unfold update
    split
    · assumption
    · cases r.mark <;> simp
  exact if_pos seen

theorem firstReceipt (t : Table) (r u : Receipt) (h : u.id = r.id) :
    update (update t r) u = update t r := by
  have seen : r.id ∈ (update t r).seen := by
    unfold update
    split
    · assumption
    · cases r.mark <;> simp
  exact if_pos (h.symm ▸ seen)

/-- The first occurrence of each receipt, allowing a prior click's ids. -/
def fresh (seen : Finset String) : List Receipt → List Receipt
  | [] => []
  | r :: rs => if r.id ∈ seen then fresh seen rs else r :: fresh (insert r.id seen) rs

def carry (t : Table) (rs : List Receipt) := rs.foldl update t

theorem countsAfter (t : Table) (rs : List Receipt) (a : Kind) (k : CostBucket) :
    (carry t rs).counts.conc k a = t.counts.conc k a +
      ((fresh t.seen rs).countP (fun r => r.kind == a && r.level == some k) : ℚ) := by
  induction rs generalizing t with
  | nil => simp [carry, fresh]
  | cons r rs ih =>
    rw [show carry t (r :: rs) = carry (update t r) rs from rfl, ih]
    by_cases h : r.id ∈ t.seen
    · simp [fresh, update, h]
    cases e : r.mark with
    | unknown | incomplete => simp [fresh, update, h, e, Receipt.level]
    | whole j =>
      by_cases ha : r.kind = a <;> by_cases hk : j = k <;>
        simp [fresh, update, h, e, Receipt.level, add, ha, hk, eq_comm (a := a) (b := r.kind),
          eq_comm (a := k) (b := j)]
      all_goals ring

theorem unknownAfter (t : Table) (rs : List Receipt) :
    (carry t rs).unknown = t.unknown + (fresh t.seen rs).countP (fun r => r.mark == .unknown) := by
  induction rs generalizing t with
  | nil => simp [carry, fresh]
  | cons r rs ih =>
    rw [show carry t (r :: rs) = carry (update t r) rs from rfl, ih]
    by_cases h : r.id ∈ t.seen
    · simp [fresh, update, h]
    cases e : r.mark <;> simp [fresh, update, h, e]
    omega

theorem partialAfter (t : Table) (rs : List Receipt) :
    (carry t rs).partialCount = t.partialCount + (fresh t.seen rs).countP
      (fun r => match r.mark with | .incomplete _ => true | _ => false) := by
  induction rs generalizing t with
  | nil => simp [carry, fresh]
  | cons r rs ih =>
    rw [show carry t (r :: rs) = carry (update t r) rs from rfl, ih]
    by_cases h : r.id ∈ t.seen
    · simp [fresh, update, h]
    cases e : r.mark <;> simp [fresh, update, h, e]
    omega

/-- DirichletLearning.accumulate_append, including receipt identities. -/
theorem betweenClicks (t : Table) (xs ys : List Receipt) :
    carry t (xs ++ ys) = carry (carry t xs) ys := List.foldl_append

theorem nextRead (t : Table) (xs : List Receipt) (r : Receipt) (a : Kind) :
    forecast (carry t (xs ++ [r])).counts a = forecast (update (carry t xs) r).counts a := by
  rw [betweenClicks]
  rfl

/-- LifecycleClick.direct with the two cost arguments exposed, as in
LifecycleTurnModel.trial. The initial (none, low) event is still the
initial reading, not an extra measured step. The trial's novelty is zero. -/
def direct (work back : CostMass) (b : ℚ) :=
  LifecycleTurnModel.trial provisional.instrument work.mass back.mass
    work.nonneg work.sum_one back.nonneg back.sum_one
    (max 0 (min 1 b)) (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
    provisional.preference

def score (c : Counts) (a : Kind) (b : ℚ) (u : SliceAction) :=
  let work := forecast c a
  let back := forecast c (if u = .attempt then .stop else a)
  (direct work back b).expectedFreeEnergy LifecycleFirstStep.obs (fun _ => u) 0

/-- LifecycleClick.channel selects the reading, not the column. On the
return channel a split still uses its own cost. Done enacts no move. -/
def scoreFor (c : Counts) (a : LifecycleClick.Action) (b : ℚ) :=
  (column a).map fun k => score c k b (LifecycleClick.channel a)

/-- LifecycleClick.wins compares only the hole scores. LifecycleClick.prior
supplies b. No comparison with a plan score is made here. -/
def wins (c : Counts) (b : ℚ) :=
  score c .attemptFill b .attempt < score c .stop provisional.adequacy .returnToOperator

theorem noNovelty (work back : CostMass) (b : ℚ) :
    (direct work back b).novelty = fun _ _ => 0 := rfl

/-- LifecycleHoleChoice.pref_eq gives the same cost factor for every
verdict. Only the two expensive levels add log 2 to the price. -/
def extra (c : CostMass) : ℝ :=
  ((c.mass .high : ℝ) + c.mass .overBudget) * Real.log 2

theorem extraBound (c : CostMass) : 0 ≤ extra c ∧ extra c ≤ Real.log 2 := by
  have h : c.mass .low + c.mass .medium + c.mass .high + c.mass .overBudget = 1 := by
    simpa [show (Finset.univ : Finset CostBucket) = {.low, .medium, .high, .overBudget} by decide,
      add_assoc] using c.sum_one
  have lo : 0 ≤ (c.mass .high : ℝ) + c.mass .overBudget := by
    exact_mod_cast add_nonneg (c.nonneg .high) (c.nonneg .overBudget)
  have hi : (c.mass .high : ℝ) + c.mass .overBudget ≤ 1 := by
    exact_mod_cast (show c.mass .high + c.mass .overBudget ≤ 1 by
      linarith [c.nonneg .low, c.nonneg .medium])
  have l := Real.log_pos (by norm_num : (1:ℝ) < 2)
  exact ⟨mul_nonneg lo l.le, by simpa [extra] using mul_le_mul_of_nonneg_right hi l.le⟩

private theorem price (c : CostMass) (v : Option ObservationValue) :
    ∑ k, (c.mass k : ℝ) * Real.log (LifecycleHoleChoice.pref (v,k)) =
      Real.log (LifecycleHoleChoice.pref (v,.low)) - extra c := by
  let p := LifecycleHoleChoice.pref (v,.low)
  have hp : p ≠ 0 := (LifecycleHoleChoice.prefPos _).ne'
  have medium : LifecycleHoleChoice.pref (v,.medium) = p := rfl
  have high : LifecycleHoleChoice.pref (v,.high) = p / 2 := by
    simp [p, LifecycleHoleChoice.pref_eq, LifecycleHoleAttemptModel.provisionalPreference,
      LifecycleHoleAttemptModel.expensiveFactor]
    all_goals ring
  have budget : LifecycleHoleChoice.pref (v,.overBudget) = p / 2 := high
  have h := costSum c
  rw [show (Finset.univ : Finset CostBucket) = {.low, .medium, .high, .overBudget} by decide] at h ⊢
  simp [Finset.sum_insert] at h ⊢
  rw [medium, high, budget, Real.log_div hp (by norm_num)]
  change (c.mass .low : ℝ) * Real.log p + _ = Real.log p - extra c
  unfold extra
  linear_combination Real.log p * h

private theorem pay (c : CostMass) (f : Option ObservationValue → ℝ) (hf : ∑ v, f v = 1) :
    -∑ o : SliceObservation, f o.1 * (c.mass o.2 : ℝ) * Real.log (LifecycleHoleChoice.pref o) =
      -(∑ v, f v * Real.log (LifecycleHoleChoice.pref (v,.low))) + extra c := by
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← Finset.mul_sum, price, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hf, one_mul]
  ring

private theorem zeroTerm (x y : ℝ) : (if x = 0 then 0 else x * y) = x * y := by
  split <;> simp_all

private theorem normal : NormalizedAtOne provisional.preference := LifecycleHoleChoice.prefSum
private theorem supported (p : SliceObservation → ℝ) : SupportsPrediction provisional.preference p :=
  fun o _ => (LifecycleHoleChoice.prefPos o).ne'

/-- The extra cost is independent of the instrument, as in
LifecycleTurnEFE.attemptInformation_eq_binEntropy_sub_instrumentEntropy.
The comparison is against the same trial with the original low point. -/
theorem attemptShift (work back : CostMass) (hb : 0 < back.mass .low) (b : ℚ) :
    (direct work back b).expectedFreeEnergy LifecycleFirstStep.obs attemptPolicy 0 =
      (LifecycleClick.direct b).expectedFreeEnergy LifecycleFirstStep.obs attemptPolicy 0 +
        (extra work : EReal) := by
  let q := LifecycleClick.attemptChance b
  let f : Option ObservationValue → ℝ
    | none => 0
    | some .passingWitness => q
    | some .recordedMismatch => 1 - q
  have hsum : ∑ v, f v = 1 := by
    rw [show (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} by decide]
    simp [f]
  have payAt (c d : CostMass) (hd : 0 < d.mass .low) :
      (direct c d b).expectedFreeEnergy LifecycleFirstStep.obs attemptPolicy 0 =
        ↑(-(∑ v, f v * Real.log (LifecycleHoleChoice.pref (v,.low))) + extra c -
          (Real.binEntropy q - instrumentEntropy provisional.instrument) : ℝ) := by
    unfold direct LifecycleFirstStep.obs
    rw [attempt_expectedFreeEnergy_eq_pragmaticCost_sub_information _ _ _ _ _ _ _ _ _ _ _ _ hd normal (supported _),
      attemptInformation_eq_binEntropy_sub_instrumentEntropy _ _ _ _ _ _ _ _ _ d.sum_one,
      CascadeEFE.pragmaticCost, attempt_push_eq_predictedOutcome _ _ _ _ _ _ d.sum_one _ _ _]
    apply congrArg (fun z : ℝ => (z : EReal))
    have eq (o : SliceObservation) :
        attemptPrediction provisional.instrument c.mass d.mass (max 0 (min 1 b)) o =
          f o.1 * (c.mass o.2 : ℝ) := by
      rcases o with ⟨(_|(_|_)), k⟩ <;>
        simp [f, q, LifecycleClick.attemptChance, SituatedTypingChoice.Forecast.passing,
          LifecycleClick.clampBelief, attemptPrediction, LifecycleTurnModel.likelihood,
          LifecycleTurn.adapterLikelihood, LifecycleTurn.instrumentLikelihood, provisional,
          LifecycleTurn.Examples.instrument, show (Finset.univ : Finset LifecycleTurnModel.SliceState) =
            {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide] <;> ring
    simp only [attempt_predictedOutcome, eq, preferenceKernel, CascadeEFE.finiteKernel,
      show provisional.preference.mass 1 = LifecycleHoleChoice.pref from rfl, zeroTerm]
    rw [pay c f hsum]
    congr 2
    simp [q, LifecycleClick.attemptChance, SituatedTypingChoice.Forecast.passing,
      LifecycleClick.clampBelief, provisional, LifecycleTurn.Examples.instrument]
    all_goals ring_nf
  rw [payAt work back hb, show LifecycleClick.direct b = direct lowPoint lowPoint b from rfl,
    payAt lowPoint lowPoint (by norm_num [lowPoint]), ← EReal.coe_add]
  simp only [extra, lowPoint, if_neg (show CostBucket.high ≠ .low by decide),
    if_neg (show CostBucket.overBudget ≠ .low by decide), Rat.cast_zero, add_zero, zero_mul]
  congr 1
  ring

theorem returnShift (work back : CostMass) (hb : 0 < back.mass .low) (b : ℚ) :
    (direct work back b).expectedFreeEnergy LifecycleFirstStep.obs returnPolicy 0 =
      ↑(LifecycleFirstStep.stopG + extra back) := by
  unfold direct LifecycleFirstStep.obs
  rw [return_expectedFreeEnergy_eq_pragmaticCost _ _ _ _ _ _ _ _ _ _ _ _ hb normal (supported _),
    CascadeEFE.pragmaticCost, return_push_eq_predictedOutcome _ _ _ _ work.sum_one _ _ _ _ _]
  apply congrArg (fun z : ℝ => (z : EReal))
  let f : Option ObservationValue → ℝ := fun v => if v = none then 1 else 0
  have eq (o : SliceObservation) :
      returnPrediction provisional.instrument work.mass back.mass (max 0 (min 1 b)) o =
        f o.1 * (back.mass o.2 : ℝ) := by
    rcases o with ⟨(_|(_|_)), k⟩ <;>
      simp [f, returnPrediction, LifecycleTurnModel.likelihood, LifecycleTurn.adapterLikelihood,
        show (Finset.univ : Finset LifecycleTurnModel.SliceState) =
          {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide]
    ring
  simp only [return_predictedOutcome, eq, preferenceKernel, CascadeEFE.finiteKernel,
    show provisional.preference.mass 1 = LifecycleHoleChoice.pref from rfl, zeroTerm]
  rw [pay back f (by simp [f])]
  simp [f, LifecycleFirstStep.stopG, LifecycleHoleChoice.pref_eq,
    LifecycleHoleAttemptModel.provisionalPreference, Real.log_div]

theorem halfWins (c : Counts) : wins c (1/2) := by
  unfold wins score
  simp only [ite_self]
  change (direct _ _ _).expectedFreeEnergy _ attemptPolicy _ <
    (direct _ _ _).expectedFreeEnergy _ returnPolicy _
  have scores := LifecycleFirstStep.scores LifecycleStart.Example.single
  rw [LifecycleFirstStep.projection] at scores
  change (LifecycleFirstStep.base provisional).expectedFreeEnergy LifecycleFirstStep.obs
    attemptPolicy 0 = _ ∧ _ at scores
  rw [attemptShift _ _ (positive _ _ _), returnShift _ _ (positive _ _ _), LifecycleClick.half,
    scores.1, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  have h : LifecycleFirstStep.typeG + Real.log 2 < LifecycleFirstStep.stopG := by
    unfold LifecycleFirstStep.typeG LifecycleFirstStep.stopG
    have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10/9)
    rw [show (10:ℝ)/9 = (9/10)⁻¹ by norm_num, Real.log_inv] at a
    have e := Real.log_lt_log (by norm_num : (0:ℝ) < 10^2)
      (by norm_num : (10:ℝ)^2 < 2^7)
    rw [Real.log_pow, Real.log_pow] at e
    norm_num at e
    rw [Real.log_div one_ne_zero (by norm_num : (10:ℝ) ≠ 0), Real.log_one]
    linarith [Real.log_two_gt_d9]
  linarith [(extraBound (forecast c .attemptFill)).2, (extraBound (forecast c .stop)).1]


/-- LifecycleClick.retryScore and the same stop column. -/
theorem retryLoses (c : Counts) (h : forecast c .stop = forecast seed .stop)
    (bound : extra (forecast seed .stop) ≤ extra (forecast c .attemptFill)) :
    ¬ wins c (1/10) := by
  unfold wins score
  simp only [ite_self]
  change ¬ (direct _ _ _).expectedFreeEnergy _ attemptPolicy _ <
    (direct _ _ _).expectedFreeEnergy _ returnPolicy _
  rw [attemptShift _ _ (positive _ _ _), returnShift _ _ (positive _ _ _),
    LifecycleClick.retryScore, ← EReal.coe_add, EReal.coe_lt_coe_iff, h]
  linarith [LifecycleClick.retryOrder]

namespace Example

/-- Distinct, measured attempts on one row. The same receipt added again
changes neither the table nor the forecast. -/
def high (id : String) : Receipt := ⟨id, .attemptFill, .whole .high⟩
def after (ids : List String) := carry initial (ids.map high)

theorem mixed :
    let t := carry initial [high "one", ⟨"two",.attemptFill,.incomplete .low⟩]
    t.counts.conc .high .attemptFill = seed.conc .high .attemptFill + 1 ∧
    t.counts.conc .low .attemptFill = seed.conc .low .attemptFill ∧ t.partialCount = 1 ∧ t.unknown = 0 := by
  dsimp only
  rw [countsAfter,countsAfter,partialAfter,unknownAfter]
  simp [initial,fresh,high,Receipt.level]

theorem scores (t : Table) :
    score t.counts .attemptFill (1/2) .attempt =
        ↑(LifecycleFirstStep.typeG + extra (forecast t.counts .attemptFill)) ∧
    score t.counts .attemptFill (1/10) .attempt =
        ↑(LifecycleClick.retryG + extra (forecast t.counts .attemptFill)) ∧
    score t.counts .stop provisional.adequacy .returnToOperator =
        ↑(LifecycleFirstStep.stopG + extra (forecast t.counts .stop)) := by
  have h := LifecycleFirstStep.scores LifecycleStart.Example.single
  rw [LifecycleFirstStep.projection] at h
  change (LifecycleFirstStep.base provisional).expectedFreeEnergy LifecycleFirstStep.obs
    attemptPolicy 0 = _ ∧ _ at h
  unfold score
  simp only [ite_self]
  change (direct _ _ _).expectedFreeEnergy _ attemptPolicy _ = _ ∧
    (direct _ _ _).expectedFreeEnergy _ attemptPolicy _ = _ ∧
    (direct _ _ _).expectedFreeEnergy _ returnPolicy _ = _
  rw [attemptShift _ _ (positive _ _ _), attemptShift _ _ (positive _ _ _),
    returnShift _ _ (positive _ _ _), LifecycleClick.half, h.1, LifecycleClick.retryScore,
    EReal.coe_add, EReal.coe_add]
  exact ⟨rfl, rfl, rfl⟩

theorem startExtra (a : Kind) : extra (forecast seed a) = Real.log 2 / 42 := by
  unfold extra
  rw [startLaw, startLaw]
  simp
  norm_num
  all_goals ring

theorem highMass (ids : List String) (n : ℕ)
    (h : ∀ k : CostBucket, (fresh initial.seen (ids.map high)).countP
        (fun r => r.kind == .attemptFill && r.level == some k) = if k = .high then n else 0) :
    (forecast (after ids).counts .attemptFill).mass .high =
      (5/42 + n) / (10 + n) := by
  change (carry initial (ids.map high)).counts.conc .high .attemptFill /
    (∑ k, (carry initial (ids.map high)).counts.conc k .attemptFill) = _
  simp only [countsAfter, h, Finset.sum_add_distrib]
  simp only [initial, seedTotal]
  simp [settings, seed, provisional, lowPoint, show Fintype.card CostBucket = 4 by decide]
  all_goals norm_num

theorem one : (forecast (after ["1"]).counts .attemptFill).mass .high = 47/462 := by
  rw [highMass _ 1 (by intro k; cases k <;> decide)]
  norm_num

def ten := ["1","2","3","4","5","6","7","8","9","10"]

theorem many : (forecast (after ten).counts .attemptFill).mass .high = 85/168 := by
  rw [highMass _ 10 (by intro k; cases k <;> decide +kernel)]
  norm_num

end Example

end
end DarkTower.WarMachine.LifecycleCostLearning
