import DarkTower.WarMachine.SituatedTypingChoice
import DarkTower.AIF.DirichletLearning

/-!
Cost alone, after a move. LifecycleClick.Action.fitRow covers the question
and all the fit judgments in its batch. The frame measures their combined
step. A separate judgment column would need another measured action.
LifecycleClick.channel groups actions for the hole forecast, not for counts.
No verdict or judge reliability is learned here. The table belongs to the
machine. A reading with a missing job is partial, even if its lower
level is known. With no lower level the reading is unknown.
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
keeps its lower level but cannot supply an observation. For either
missing cost the frame gives the job ids it knows. An empty list means
no ids were supplied. It never makes a partial cost whole. -/
inductive Measurement where
  | whole (level : CostBucket)
  | incomplete (lower : CostBucket) (missing : List String)
  | unknown (missing : List String)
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
    | .unknown _ => {next with unknown := t.unknown + 1}
    | .incomplete .. => {next with partialCount := t.partialCount + 1}
    | .whole k => {next with counts := add t.counts r.kind k}

theorem unknownStep (t : Table) (r : Receipt) (h : r.id ∉ t.seen) (jobs : List String) (e : r.mark = .unknown jobs) :
    (update t r).counts = t.counts ∧ (update t r).unknown = t.unknown + 1 := by
  simp [update, h, e]

theorem partialStep (t : Table) (r : Receipt) (h : r.id ∉ t.seen) (k : CostBucket)
    (jobs : List String) (e : r.mark = .incomplete k jobs) :
    (update t r).counts = t.counts ∧ (update t r).partialCount = t.partialCount + 1 := by
  simp [update, h, e]

/-- Replacing the list on a missing cost is a change to the record only. -/
def Receipt.withJobs (r : Receipt) (jobs : List String) : Receipt :=
  {r with mark := match r.mark with
    | .whole k => .whole k
    | .incomplete k _ => .incomplete k jobs
    | .unknown _ => .unknown jobs}

theorem updateNames (t : Table) (r : Receipt) (jobs : List String) :
    update t (r.withJobs jobs) = update t r := by
  cases r with
  | mk id kind mark => cases mark <;> rfl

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

theorem carryNames (t : Table) (rs : List Receipt) (names : Receipt → List String) :
    carry t (rs.map fun r => r.withJobs (names r)) = carry t rs := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    simp only [carry,List.map_cons,List.foldl_cons,updateNames]
    exact ih _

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
    (carry t rs).unknown = t.unknown + (fresh t.seen rs).countP (fun r => match r.mark with | .unknown _ => true | _ => false) := by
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
      (fun r => match r.mark with | .incomplete .. => true | _ => false) := by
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

/-- The legacy low-cost projection, shared with LifecycleClick.direct. -/
def fixedDirect (b : ℚ) :=
  LifecycleFirstStep.base { provisional with
    adequacy := max 0 (min 1 b)
    lo := le_max_left _ _
    hi := max_le zero_le_one (min_le_left _ _) }

theorem fixedHalf : fixedDirect (1/2) = LifecycleFirstStep.base provisional := by
  unfold fixedDirect
  congr 1
  simp [provisional]
  norm_num

def fixedClamp (b : ℚ) := max 0 (min 1 b)
def fixedChance (b : ℚ) := SituatedTypingChoice.Forecast.pass (fixedClamp b)

/-- LifecycleClick.direct with the two cost arguments exposed, as in
LifecycleTurnModel.trial. The initial (none, low) event is still the
initial reading, not an extra measured step. The trial's novelty is zero. -/
def direct (work back : CostMass) (b : ℚ)
    (C : LifecycleTurnModel.DeclaredPreference := provisional.preference) :=
  LifecycleTurnModel.trial provisional.instrument work.mass back.mass
    work.nonneg work.sum_one back.nonneg back.sum_one
    (max 0 (min 1 b)) (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
    C

def score (c : Counts) (a : Kind) (b : ℚ) (u : SliceAction)
    (C : LifecycleTurnModel.DeclaredPreference := provisional.preference) :=
  let work := forecast c a
  let back := forecast c (if u = .attempt then .stop else a)
  (direct work back b C).expectedFreeEnergy LifecycleFirstStep.obs (fun _ => u) 0

/-- LifecycleClick.wins compares only the hole scores. LifecycleClick.prior
supplies b. No comparison with a plan score is made here. -/
def wins (c : Counts) (b : ℚ) (C : LifecycleTurnModel.DeclaredPreference := provisional.preference) :=
  score c .attemptFill b .attempt C < score c .stop provisional.adequacy .returnToOperator C

theorem noNovelty (work back : CostMass) (b : ℚ)
    (C : LifecycleTurnModel.DeclaredPreference := provisional.preference) :
    (direct work back b C).novelty = fun _ _ => 0 := rfl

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
      (fixedDirect b).expectedFreeEnergy LifecycleFirstStep.obs attemptPolicy 0 +
        (extra work : EReal) := by
  let q := fixedChance b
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
        simp [f, q, fixedChance, SituatedTypingChoice.Forecast.passing,
          fixedClamp, attemptPrediction, LifecycleTurnModel.likelihood,
          LifecycleTurn.adapterLikelihood, LifecycleTurn.instrumentLikelihood, provisional,
          LifecycleTurn.Examples.instrument, show (Finset.univ : Finset LifecycleTurnModel.SliceState) =
            {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} by decide] <;> ring
    simp only [attempt_predictedOutcome, eq, preferenceKernel, CascadeEFE.finiteKernel,
      show provisional.preference.mass 1 = LifecycleHoleChoice.pref from rfl, zeroTerm]
    rw [pay c f hsum]
    congr 2
    simp [q, fixedChance, SituatedTypingChoice.Forecast.passing,
      fixedClamp, provisional, LifecycleTurn.Examples.instrument]
    all_goals ring_nf
  rw [payAt work back hb, show fixedDirect b = direct lowPoint lowPoint b from rfl,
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
  rw [attemptShift _ _ (positive _ _ _), returnShift _ _ (positive _ _ _), fixedHalf,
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


namespace Example

theorem startExtra (a : Kind) : extra (forecast seed a) = Real.log 2 / 42 := by
  unfold extra
  rw [startLaw, startLaw]
  simp
  norm_num
  all_goals ring

end Example

/-- Only the attempt and stop columns are read by the choice.
All seven are learned, including these five without a reader. -/
def usedForChoice : Kind → Bool
  | .attemptFill | .stop => true
  | _ => false

theorem attemptCost (c : Counts) (b : ℚ) :
    score c .attemptFill b .attempt =
      (fixedDirect b).expectedFreeEnergy LifecycleFirstStep.obs attemptPolicy 0 +
      (extra (forecast c .attemptFill) : EReal) :=
  attemptShift _ _ (positive _ _ _) b

theorem stopCost (c : Counts) :
    score c .stop provisional.adequacy .returnToOperator =
      (fixedDirect provisional.adequacy).expectedFreeEnergy LifecycleFirstStep.obs returnPolicy 0 +
      (extra (forecast c .stop) : EReal) :=
  by
    have h := (LifecycleFirstStep.scores LifecycleStart.Example.single).2
    rw [LifecycleFirstStep.projection] at h
    change (LifecycleFirstStep.base provisional).expectedFreeEnergy LifecycleFirstStep.obs returnPolicy 0 = _ at h
    rw [show fixedDirect provisional.adequacy = LifecycleFirstStep.base provisional from fixedHalf,h,← EReal.coe_add]
    exact returnShift _ _ (positive _ _ _) _

theorem shiftOrder (x y : EReal) (d : ℝ) :
    x + d ≤ y + d ↔ x ≤ y := (EReal.addLECancellable_coe d).add_le_add_iff_right

theorem startWins (b : ℚ) :
    wins seed b ↔ (fixedDirect b).expectedFreeEnergy LifecycleFirstStep.obs attemptPolicy 0 <
      (fixedDirect provisional.adequacy).expectedFreeEnergy LifecycleFirstStep.obs returnPolicy 0 := by
  rw [wins,attemptCost,stopCost,Example.startExtra,Example.startExtra,lt_iff_not_ge,lt_iff_not_ge,shiftOrder]



end
end DarkTower.WarMachine.LifecycleCostLearning
