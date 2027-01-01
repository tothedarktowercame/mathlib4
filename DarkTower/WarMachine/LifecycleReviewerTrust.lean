import DarkTower.WarMachine.LifecycleReviewerTable
import DarkTower.AIF.PrecisionLearning

/-!
One likelihood precision for the adequacy reviewer, pooled across missions.
A finer pool would use a stable reviewer identity and comparable statement
and check conditions. Only LifecycleReviewerTable receipts train it. The
first rate, floor and retention are provisional. The floor keeps the
reciprocal defined and caps precision at the starting value in this example.
The later check is read at its existing fixed reliability. No live choice
reads this file.
-/
namespace DarkTower.WarMachine.LifecycleReviewerTrust
open DarkTower.AIF
open LifecycleReviewerTable (Counts Receipt Key)
open LifecycleHole (TypingVerdict)
open scoped BigOperators Classical
noncomputable section

def provisional : PrecisionSettings Unit where
  rate₁ := fun _ => 1
  rate₁_pos _ := by norm_num
  floor := 1
  floor_pos := by norm_num
  omega := 1
  omega_pos := by norm_num
  omega_le := le_rfl
  muted := fun _ => false

/-- True is the adequate word. There is only one kind of reading here. -/
def word (a : Bool) : TypingVerdict := if a then .adequate else .inadequate

def reviewer (c : Counts) : Modal Bool (fun _ : Unit => Bool) where
  A _ b a := LifecycleReviewerTable.law c b (word a)
  A_nonneg _ b a := by
    exact_mod_cast (LifecycleReviewerTable.positive c b (word a)).le
  A_sum _ b := by
    rw [Fintype.sum_bool]
    simpa [word, add_comm] using congrArg (fun x : ℚ => (x : ℝ))
      (LifecycleReviewerTable.column c b)

def tempered (c : Counts) (z : ℝ) (b a : Bool) : ℝ :=
  ((reviewer c).temper (fun _ _ => z)).A () b a

theorem atOne (c : Counts) (b a : Bool) :
    tempered c 1 b a = LifecycleReviewerTable.law c b (word a) :=
  (reviewer c).temper_one _ _ _ _ rfl

theorem today (b a : Bool) :
    tempered LifecycleReviewerTable.seed 1 b a = SituatedTypingChoice.channel b (word a) :=
  (atOne _ _ _).trans (LifecycleReviewerTable.startLaw _ _)

theorem atZero (c : Counts) (b a : Bool) :
    tempered c 0 b a = 1/2 := by
  unfold tempered
  rw [(reviewer c).temper_zero _ _ _ _ rfl]
  norm_num

def verdictLaw {I J : Type} (c : Counts) (z : ℝ) (p : CascadeBuild.Partial I J)
    (h : SituatedTypingChoice.Bits I) : SituatedTypingChoice.D → ℝ :=
  match p.last with
  | none => CascadeBuild.noneDueMass
  | some i => CascadeBuild.dueMass (fun v => tempered c z (h i) (decide (v = .adequate)))

theorem verdictOne {I J : Type} (c : Counts) (p : CascadeBuild.Partial I J)
    (h : SituatedTypingChoice.Bits I) :
    verdictLaw c 1 p h = LifecycleReviewerTable.verdictLaw c p h := by
  cases last : p.last with
  | none => simp [verdictLaw, LifecycleReviewerTable.verdictLaw, last]
  | some i =>
    simp only [verdictLaw, LifecycleReviewerTable.verdictLaw, last]
    apply congrArg CascadeBuild.dueMass
    funext v
    cases v <;> simp [atOne, word]

theorem verdictToday {I J : Type} (p : CascadeBuild.Partial I J)
    (h : SituatedTypingChoice.Bits I) :
    verdictLaw LifecycleReviewerTable.seed 1 p h = SituatedTypingChoice.adequacy p h :=
  (verdictOne _ _ _).trans (LifecycleReviewerTable.startVerdict _ _)

def posterior (c : Counts) (z p : ℝ) (a : Bool) :=
  (tempered c z true a * p) /
    (tempered c z true a * p + tempered c z false a * (1-p))

theorem posteriorOne (c : Counts) (p : ℚ) (a : Bool) :
    posterior c 1 p a = (LifecycleReviewerTable.posterior c p (word a) : ℝ) := by
  simp [posterior, atOne, LifecycleReviewerTable.posterior]

theorem posteriorToday (p : ℚ) (a : Bool) :
    posterior LifecycleReviewerTable.seed 1 p a =
      (LifecycleClick.update p (word a).asObservationValue : ℝ) := by
  rw [posteriorOne, LifecycleReviewerTable.startPosterior]

theorem zeroPosterior (c : Counts) (p : ℝ) (a : Bool) :
    posterior c 0 p a = p := by
  simp only [posterior, atZero]
  rw [show (1/2:ℝ) * p + 1/2 * (1-p) = 1/2 by ring]
  ring

def observed (a : Receipt) (_ : ℕ) (_ : Unit) (v : Bool) : ℝ :=
  if word v = a.judgment.word then 1 else 0

def estimate (a : Receipt) (_ : ℕ) (b : Bool) : ℝ :=
  LifecycleReviewerTable.estimate a.result b

/-- One observed verdict with the weights from its later independent check.
There are no other readings in this precision update. -/
def rawRate (c : Counts) (prior : ℝ) (a : Receipt) (z : ℝ) : ℝ :=
  (reviewer c).precisionRateKind (fun _ _ => z) (fun _ _ => true)
    (fun _ => prior) 0 (observed a) (estimate a) ()

theorem rawRateOne (c : Counts) (prior : ℝ) (a : Receipt) (z : ℝ) :
    rawRate c prior a z = prior + ∑ b : Bool, estimate a 0 b * ∑ v : Bool,
      (tempered c z b v - observed a 0 () v) * Real.log ((reviewer c).A () b v) := by
  simp [rawRate, Modal.precisionRateKind, Modal.precisionRateOn, tempered]

private theorem hasSettlement (s : PrecisionSettings Unit) (c : Counts)
    (prior : ℝ) (a : Receipt) :
    ∃ z : ℝ, (0 < z ∧ z ≤ 1 / s.floor) ∧ z = 1 / max s.floor (rawRate c prior a z) := by
  obtain ⟨z, bounds, eq⟩ := (reviewer c).exists_kindSettled s.floor_pos
    (fun _ _ => true) (fun _ => prior) 0 (observed a) (estimate a)
  exact ⟨z (), bounds (), eq ()⟩

def settled (s : PrecisionSettings Unit) (c : Counts) (prior : ℝ) (a : Receipt) : ℝ :=
  Classical.choose (hasSettlement s c prior a)

theorem settlement (s : PrecisionSettings Unit) (c : Counts) (prior : ℝ) (a : Receipt) :
    (0 < settled s c prior a ∧ settled s c prior a ≤ 1 / s.floor) ∧
    settled s c prior a = 1 / max s.floor (rawRate c prior a (settled s c prior a)) :=
  Classical.choose_spec (hasSettlement s c prior a)

def step (s : PrecisionSettings Unit) (c : Counts) (prior : ℝ) (a : Receipt) : ℝ :=
  s.carriedRate (fun _ => prior) (fun _ => rawRate c prior a (settled s c prior a)) ()

theorem stepRule (s : PrecisionSettings Unit) (c : Counts) (prior : ℝ) (a : Receipt) :
    step s c prior a = s.carriedRate (fun _ => prior)
      (fun m => (reviewer c).rateKindScalar (fun _ _ => true) (fun _ => prior)
        0 (observed a) (estimate a) m (settled s c prior a)) () := rfl

def precision (s : PrecisionSettings Unit) (rate : ℝ) : ℝ :=
  s.priorPrecision (S := Unit) (fun _ => rate) () ()

theorem preciseAfter (c : Counts) (prior : ℝ) (a : Receipt) :
    precision provisional (step provisional c prior a) = settled provisional c prior a := by
  exact provisional.priorPrecision_carried rfl _ _ (fun _ => settled provisional c prior a)
    rfl (settlement provisional c prior a).2 ()

structure Table where
  rate : ℝ
  seen : Finset Key

def initial (s : PrecisionSettings Unit) : Table := ⟨s.rate₁ (), ∅⟩

theorem startPrecision : precision provisional (initial provisional).rate = 1 := by
  norm_num [precision, initial, provisional, PrecisionSettings.priorPrecision]

def update (s : PrecisionSettings Unit) (c : Counts) (t : Table) (a : Receipt) : Table :=
  if a.id ∈ t.seen then t else ⟨step s c t.rate a, insert a.id t.seen⟩

theorem firstReceipt (s : PrecisionSettings Unit) (c : Counts) (t : Table)
    (a b : Receipt) (same : b.id = a.id) : update s c (update s c t a) b = update s c t a := by
  have seen : a.id ∈ (update s c t a).seen := by
    unfold update
    split
    · assumption
    · simp
  have seen' : b.id ∈ (update s c t a).seen := same.symm ▸ seen
  exact if_pos seen'

theorem once (s : PrecisionSettings Unit) (c : Counts) (t : Table) (a : Receipt) :
    update s c (update s c t a) a = update s c t a := firstReceipt s c t a a rfl

def carry (s : PrecisionSettings Unit) (c : Counts) (t : Table) (xs : List Receipt) :=
  xs.foldl (update s c) t

theorem betweenClicks (s : PrecisionSettings Unit) (c : Counts) (t : Table)
    (xs ys : List Receipt) : carry s c t (xs ++ ys) = carry s c (carry s c t xs) ys :=
  List.foldl_append

/-- The probability of either correct word under the symmetric starting law. -/
def agreement (z : ℝ) : ℝ := (9 : ℝ) ^ z / (9 ^ z + 1)

private theorem seedEntries (b a : Bool) :
    (reviewer LifecycleReviewerTable.seed).A () b a = if b = a then 9/10 else 1/10 := by
  change (LifecycleReviewerTable.law LifecycleReviewerTable.seed b (word a) : ℝ) = _
  rw [LifecycleReviewerTable.startLaw]
  cases b <;> cases a <;> norm_num [word, (SituatedTypingChoice.channelValues _).1,
    (SituatedTypingChoice.channelValues _).2]

theorem symmetric (z : ℝ) (b a : Bool) :
    tempered LifecycleReviewerTable.seed z b a =
      if b = a then agreement z else 1 - agreement z := by
  have pow : (9/10 : ℝ) ^ z = (9 : ℝ)^z * (1/10 : ℝ)^z := by
    rw [show (9/10 : ℝ) = 9 * (1/10) by ring, Real.mul_rpow (by norm_num) (by norm_num)]
  have p : 0 < (9 : ℝ)^z := Real.rpow_pos_of_pos (by norm_num) _
  have s : 0 < (1/10 : ℝ)^z := Real.rpow_pos_of_pos (by norm_num) _
  cases b <;> cases a <;>
    simp [tempered, Modal.temper, Modal.partition, seedEntries, pow, agreement] <;>
    field_simp [s.ne', show (9:ℝ)^z + 1 ≠ 0 by positivity,
      show 1 + (9:ℝ)^z ≠ 0 by positivity,
      show (9:ℝ)^z * (1/10:ℝ)^z + (1/10:ℝ)^z ≠ 0 by positivity,
      show (1/10:ℝ)^z + (9:ℝ)^z * (1/10:ℝ)^z ≠ 0 by positivity] <;> ring

theorem agreementMono : StrictMono agreement := by
  intro x y h
  have px : 0 < (9 : ℝ)^x := Real.rpow_pos_of_pos (by norm_num) _
  have py : 0 < (9 : ℝ)^y := Real.rpow_pos_of_pos (by norm_num) _
  simp only [agreement]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have e := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 9) h
  nlinarith only [e]

theorem agreementHalf : agreement (1/2) = 3/4 := by
  unfold agreement
  rw [← Real.sqrt_eq_rpow, show Real.sqrt 9 = 3 by norm_num]
  norm_num

theorem agreementZero : agreement 0 = 1/2 := by norm_num [agreement]

def checkedAgreement (a : Receipt) : ℝ :=
  estimate a 0 (decide (a.judgment.word = .adequate))

/-- At the symmetric seed both words have the same residual form.
The later check decides how much state mass supports the word. -/
theorem seedRate (prior : ℝ) (a : Receipt) (z : ℝ) :
    rawRate LifecycleReviewerTable.seed prior a z =
      prior + (agreement z - checkedAgreement a) * Real.log 9 := by
  rw [rawRateOne]
  simp only [Fintype.sum_bool, seedEntries, symmetric]
  have logOdds : Real.log 9 = Real.log (9/10) - Real.log (1/10) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  rw [logOdds]
  cases hw : a.judgment.word <;> cases hr : a.result <;>
    simp [observed, checkedAgreement, word, estimate, hw, hr,
      (LifecycleReviewerTable.estimateValues _).1, (LifecycleReviewerTable.estimateValues _).2] <;> ring

theorem firstPass (a : Receipt) (verdict : a.judgment.word = .adequate)
    (pass : a.result = .passingWitness) :
    precision provisional (step provisional LifecycleReviewerTable.seed 1 a) = 1 := by
  let c := LifecycleReviewerTable.seed
  let z := settled provisional c 1 a
  obtain ⟨⟨_, bound⟩, eq⟩ := settlement provisional c 1 a
  have atMostOne : z ≤ 1 := by
    simpa [provisional, z] using bound
  have atMostNine : agreement z ≤ 9/10 := by
    calc
      agreement z ≤ agreement 1 := agreementMono.monotone atMostOne
      _ = 9/10 := by norm_num [agreement]
  have checked : checkedAgreement a = 9/10 := by
    norm_num [checkedAgreement, estimate, verdict, pass,
      (LifecycleReviewerTable.estimateValues true).1]
  have logNonneg : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have rate : rawRate c 1 a z ≤ 1 := by
    rw [seedRate, checked]
    linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr atMostNine) logNonneg]
  have root : z = 1 := by
    change z = 1 / max 1 (rawRate c 1 a z) at eq
    simpa [max_eq_left rate] using eq
  exact (preciseAfter c 1 a).trans root

open LifecycleReviewerTable (wanted shortRisk wholeRisk)
open SituatedTypingChoice.Forecast (riskAt passing)

def chance (c : Counts) (z : ℝ) (p : ℚ) : ℝ :=
  ((p : ℝ) * tempered c z true true + (1-(p : ℝ)) * tempered c z false true) *
    SituatedTypingChoice.Forecast.pass (1/2)

def readingCost (c : Counts) (z : ℝ) :=
  let a := tempered c z true true
  let b := tempered c z false true
  (LifecycleReviewerTable.entropy a + LifecycleReviewerTable.entropy b) / 2 -
    LifecycleReviewerTable.entropy ((a+b)/2)

def score (c : Counts) (z : ℝ) (u : Finset (Fin 3)) (b : ℚ) :=
  readingCost c z + riskAt wanted ∅ u (chance c z b)

theorem chanceOne (c : Counts) (b : ℚ) :
    chance c 1 b = LifecycleReviewerTable.chance c b := by
  simp [chance, atOne, word, LifecycleReviewerTable.chance]

theorem scoreOne (c : Counts) (u : Finset (Fin 3)) (b : ℚ) :
    score c 1 u b = LifecycleReviewerTable.score c wanted u b := by
  simp [score, readingCost, atOne, word, chanceOne, LifecycleReviewerTable.score,
    LifecycleReviewerTable.readingCost]

namespace Example

open LifecycleReviewerTable (seed)
open LifecycleReviewerTable.Example (saved mismatch diagnosis)

def short (z : ℝ) := score seed z {0} (9/10)
def whole (z : ℝ) := score seed z wanted (1/2)

/-- The same saved judgment and independent statement diagnosis used by
LifecycleReviewerTable.Example.linked. -/
def faults := LifecycleReviewerTable.fromSave (saved mismatch (some (diagnosis .statement)))

def after : ℝ := precision provisional (carry provisional seed (initial provisional) faults).rate

private theorem firstFault (a : Receipt) (observed : a.judgment.word = .adequate)
    (fault : a.result = .recordedMismatch) :
    0 < settled provisional seed 1 a ∧ settled provisional seed 1 a ≤ 1/2 := by
  obtain ⟨⟨positive, _⟩, eq⟩ := settlement provisional seed 1 a
  refine ⟨positive, le_of_not_gt ?_⟩
  intro tooHigh
  have agree := (agreementMono tooHigh).le
  rw [agreementHalf] at agree
  have stronger : 2 < Real.log 9 := by
    have e : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at e
    norm_num at e
    linarith [Real.log_two_gt_d9]
  have checked : checkedAgreement a = 1/10 := by
    norm_num [checkedAgreement, estimate, observed, fault,
      (LifecycleReviewerTable.estimateValues _).2]
  rw [seedRate, checked] at eq
  have raw : 2 ≤ 1 + (agreement (settled provisional seed 1 a) - 1/10) * Real.log 9 := by
    nlinarith [mul_nonneg (show 0 ≤ agreement (settled provisional seed 1 a) - 3/4 by linarith)
      (show 0 ≤ Real.log 9 by linarith)]
  have m := le_trans raw (le_max_right provisional.floor
    (1 + (agreement (settled provisional seed 1 a) - 1/10) * Real.log 9))
  have bound := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) m
  rw [← eq] at bound
  exact (not_le_of_gt tooHigh) bound

theorem evidence : 0 < after ∧ after ≤ 1/2 := by
  let a := faults[0]'(by decide +kernel)
  have one : faults = [a] := rfl
  unfold after
  rw [one]
  simp only [carry, List.foldl_cons, List.foldl_nil, update, initial, provisional]
  exact (preciseAfter seed 1 a).symm ▸ firstFault a rfl rfl

theorem chances (z : ℝ) :
    chance seed z (9/10) = 1/20 + (2/5) * agreement z ∧ chance seed z (1/2) = 1/4 := by
  constructor <;> norm_num [chance, symmetric, passing] <;> ring

private def shortTerm (q : ℝ) := (1-q) * Real.log (1-q) + q * Real.log (q/3)

private theorem shortLess (x y : ℝ) (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1/2) :
    shortTerm y ≤ shortTerm x := by
  have yp : 0 < y := hx.trans_le h
  have xp : 0 < 1-x := by linarith
  have yp' : 0 < 1-y := by linarith
  have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos yp hx)) hx.le
  have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos yp' xp)) xp.le
  rw [mul_sub,mul_div_cancel₀ _ hx.ne',Real.log_div yp.ne' hx.ne'] at a
  rw [mul_sub,mul_div_cancel₀ _ xp.ne',Real.log_div yp'.ne' xp.ne'] at b
  have c := Real.log_le_log (div_pos yp (by norm_num : (0:ℝ) < 3))
    (show y/3 ≤ 1-y by linarith)
  have d := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr h)
  rw [Real.log_div yp.ne' (by norm_num : (3:ℝ) ≠ 0)] at d
  unfold shortTerm
  rw [Real.log_div hx.ne' (by norm_num),Real.log_div yp.ne' (by norm_num)]
  linarith

theorem freshApproval : posterior seed 1 (1/2) true = 9/10 := by
  norm_num [posterior, symmetric, agreement]

theorem belowThreshold : posterior seed after (1/2) true < 4/5 := by
  have hi : agreement after ≤ 3/4 := by
    rw [← agreementHalf]
    exact agreementMono.monotone evidence.2
  simp only [posterior, symmetric, if_true, Bool.false_eq_true, if_false]
  rw [show agreement after * (1/2) + (1 - agreement after) * (1 - 1/2) = (1/2 : ℝ) by ring]
  linarith [show agreement after * (1/2) / (1/2) = agreement after by ring]

theorem firstChoice : short 1 < whole 1 := by
  simpa only [short, whole, scoreOne, LifecycleReviewerTable.short, LifecycleReviewerTable.whole]
    using LifecycleReviewerTable.firstChoice

theorem nextChoice : whole after < short after := by
  have lo : 1/2 ≤ agreement after := by
    rw [← agreementZero]
    exact agreementMono.monotone evidence.1.le
  have hi : agreement after ≤ 3/4 := by
    rw [← agreementHalf]
    exact agreementMono.monotone evidence.2
  have h := LifecycleReviewerTable.nextChoice
  unfold LifecycleReviewerTable.short LifecycleReviewerTable.whole LifecycleReviewerTable.score at h
  rw [LifecycleReviewerTable.chances.2.2.1, LifecycleReviewerTable.chances.2.2.2,
    shortRisk, wholeRisk] at h
  have cmp : riskAt wanted ∅ wanted (1/4) < shortTerm (37/100) := by
    rw [wholeRisk]
    unfold shortTerm
    linarith
  have mono := shortLess (1/20 + (2/5) * agreement after) (37/100)
    (by linarith) (by linarith) (by norm_num)
  unfold short whole score
  rw [(chances after).1, (chances after).2, shortRisk]
  exact add_lt_add_right (cmp.trans_le mono) _

def choose (z : ℝ) : LifecycleReviewerTable.Fit :=
  if short z < whole z then .short else .whole

theorem choice : choose 1 = .short ∧ choose after = .whole := by
  simp [choose, firstChoice, nextChoice.not_gt]

end Example

end
end DarkTower.WarMachine.LifecycleReviewerTrust
