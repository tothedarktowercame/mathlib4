import DarkTower.WarMachine.LifecycleUpperOutside

/-! O6 for the actual outside answer kernel, with an optional exact rational
check and counterexamples to unconditional monotonicity. -/
namespace DarkTower.WarMachine.LifecycleUpperAnswerMonotone

set_option linter.unusedSectionVars false

open scoped BigOperators
open DarkTower.AIF LifecycleTurn LifecycleUpper LifecycleUpperOperator LifecycleUpperOutside
open OutsideKindRecord

/-! The comparison is for the same predicted state prior, linked input and
step temperature. At a later step it applies within each policy with that
policy's prior fixed across the comparison, not to a mixture whose policy
weights may change. At step zero all policies share the handed prior. -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Pairwise min/max comparison; also defined for empty truth classes. -/
def Separates {α : Type} (lt : α → α → Prop) (c : ι) (L : UpperState ι → α) : Prop :=
  ∀ y n, y.2 c = .holds → n.2 c = .fails → lt (L n) (L y)

noncomputable def evidence (q L : UpperState ι → ℝ) : ℝ := ∑ s, q s * L s
noncomputable def reweight (q L : UpperState ι → ℝ) (s : UpperState ι) : ℝ :=
  q s * L s / evidence q L

private def yesSet (c : ι) : Finset (UpperState ι) := Finset.univ.filter fun s => s.2 c = .holds
private def noSet (c : ι) : Finset (UpperState ι) := Finset.univ.filter fun s => s.2 c = .fails

private theorem split_truth (c : ι) (f : UpperState ι → ℝ) :
    (∑ s, f s) = (∑ s ∈ yesSet c, f s) + ∑ s ∈ noSet c, f s := by
  have h : (Finset.univ.filter fun s : UpperState ι => ¬ s.2 c = .holds) = noSet c := by
    ext s; simp only [noSet, Finset.mem_filter, Finset.mem_univ, true_and]
    cases s.2 c <;> simp
  rw [← h, yesSet, Finset.sum_filter_add_sum_filter_not]

private theorem share_sum (q : UpperState ι → ℝ) (c : ι) :
    holdsShare q c = ∑ s ∈ yesSet c, q s := by
  simp [holdsShare, yesSet, Finset.sum_filter]

private theorem comparison_expansion (q L : UpperState ι → ℝ) (c : ι)
    (h1 : ∑ s, q s = 1) :
    (∑ y ∈ yesSet c, ∑ n ∈ noSet c, q y * q n * (L y - L n)) =
      (∑ y ∈ yesSet c, q y * L y) - holdsShare q c * evidence q L := by
  have hz := split_truth c q
  rw [h1] at hz
  rw [share_sum, evidence, split_truth c (fun s => q s * L s)]
  calc
    _ = ∑ y ∈ yesSet c, ∑ n ∈ noSet c,
        (q y * L y * q n - q y * (q n * L n)) := by
      apply Finset.sum_congr rfl; intro y _
      apply Finset.sum_congr rfl; intro n _; ring
    _ = _ := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [show (∑ s ∈ noSet c, q s) = 1 - ∑ s ∈ yesSet c, q s by linarith]
      ring

private theorem share_times_evidence (q L : UpperState ι → ℝ) (c : ι)
    (hp : 0 < evidence q L) :
    holdsShare (reweight q L) c * evidence q L = ∑ y ∈ yesSet c, q y * L y := by
  rw [share_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  exact div_mul_cancel₀ _ hp.ne'

private theorem pair_nonneg (q L : UpperState ι → ℝ) (c : ι) (hq : ∀ s, 0 ≤ q s)
    (h : Separates (· ≤ ·) c L) (y) (hy : y ∈ yesSet c) (n) (hn : n ∈ noSet c) :
    0 ≤ q y * q n * (L y - L n) :=
  mul_nonneg (mul_nonneg (hq y) (hq n))
    (sub_nonneg.mpr (h y n (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hn).2))

/-- O6 for the in-use column and a shared-prior Bayes comparison. `q` is
already conditioned on the linked input, but not on the outside receipt. -/
theorem share_nondecrease (q : Belief (UpperState ι)) (c : ι) (L : UpperState ι → ℝ)
    (he : 0 < evidence q.p L) (h : Separates (· ≤ ·) c L) :
    holdsShare q.p c ≤ holdsShare (reweight q.p L) c := by
  have hsum : 0 ≤ ∑ y ∈ yesSet c, ∑ n ∈ noSet c, q.p y * q.p n * (L y - L n) :=
    Finset.sum_nonneg fun y hy => Finset.sum_nonneg fun n hn => pair_nonneg q.p L c q.nonneg h y hy n hn
  rw [comparison_expansion q.p L c q.sum_one, ← share_times_evidence q.p L c he] at hsum
  exact le_of_mul_le_mul_right (sub_nonneg.mp hsum) he

theorem share_increase (q : Belief (UpperState ι)) (c : ι) (L : UpperState ι → ℝ)
    (he : 0 < evidence q.p L) (h : Separates (· < ·) c L)
    (h0 : 0 < holdsShare q.p c) (h1 : holdsShare q.p c < 1) :
    holdsShare q.p c < holdsShare (reweight q.p L) c := by
  have find (F : Finset (UpperState ι)) (hp : 0 < ∑ s ∈ F, q.p s) : ∃ s ∈ F, 0 < q.p s := by
    by_contra! hn
    exact hp.not_ge (Finset.sum_nonpos hn)
  rw [share_sum] at h0 h1
  have hf : 0 < ∑ s ∈ noSet c, q.p s := by
    have hz := split_truth c q.p
    rw [q.sum_one] at hz
    linarith
  obtain ⟨y, hy, hqy⟩ := find _ h0
  obtain ⟨n, hn, hqn⟩ := find _ hf
  have hn' : Separates (· ≤ ·) c L := fun y n hy hn => (h y n hy hn).le
  have hsum : 0 < ∑ y ∈ yesSet c, ∑ n ∈ noSet c, q.p y * q.p n * (L y - L n) :=
    Finset.sum_pos' (fun y hy => Finset.sum_nonneg fun n hn => pair_nonneg q.p L c q.nonneg hn' y hy n hn)
      ⟨y, hy, Finset.sum_pos' (fun n hn => pair_nonneg q.p L c q.nonneg hn' y hy n hn)
        ⟨n, hn, mul_pos (mul_pos hqy hqn)
          (sub_pos.mpr (h y n (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hn).2))⟩⟩
  rw [comparison_expansion q.p L c q.sum_one, ← share_times_evidence q.p L c he] at hsum
  exact lt_of_mul_lt_mul_right (sub_pos.mp hsum) he.le

/-- Exact change formula. The two conditional means use the linked-only belief. -/
theorem share_change (q : Belief (UpperState ι)) (c : ι) (L : UpperState ι → ℝ)
    (he : 0 < evidence q.p L) (hp : 0 < holdsShare q.p c) (hp' : holdsShare q.p c < 1) :
    holdsShare (reweight q.p L) c - holdsShare q.p c =
      let p := holdsShare q.p c
      p * (1-p) * ((∑ s ∈ yesSet c, q.p s * L s) / p -
        (∑ s ∈ noSet c, q.p s * L s) / (1-p)) / evidence q.p L := by
  dsimp
  have hm := share_times_evidence q.p L c he
  have hs := split_truth c (fun s => q.p s * L s)
  change evidence q.p L = _ at hs
  rw [(eq_div_iff he.ne').mpr hm]
  have hsum : (∑ s ∈ yesSet c, q.p s * L s) + ∑ s ∈ noSet c, q.p s * L s ≠ 0 :=
    hs ▸ he.ne'
  rw [hs]
  field_simp [hsum, hp.ne', (sub_pos.mpr hp').ne']; ring

/-- The no-answer posterior already incorporates the linked input. -/
noncomputable def linkedBelief (prior : Belief (UpperState ι)) (linked : UpperState ι → ℝ)
    (hl : ∀ s, 0 ≤ linked s) (he : 0 < evidence prior.p linked) : Belief (UpperState ι) where
  p := reweight prior.p linked
  nonneg := fun s => div_nonneg (mul_nonneg (prior.nonneg s) (hl s)) he.le
  sum_one := by simp only [reweight, ← Finset.sum_div]; exact div_self he.ne'

private theorem reweight_product (q l L : UpperState ι → ℝ) (he : 0 < evidence q l)
    (hpost : 0 < evidence (reweight q l) L) :
    reweight (reweight q l) L = reweight q (fun s => l s * L s) := by
  have h : evidence (reweight q l) L = evidence q (fun s => l s * L s) / evidence q l := by
    simp only [evidence, reweight, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hp : evidence q (fun s => l s * L s) ≠ 0 := by
    intro hz; rw [h, hz, zero_div] at hpost; exact hpost.false
  funext s
  change reweight q l s * L s / evidence (reweight q l) L = _
  rw [h]
  unfold reweight
  field_simp [he.ne', hp]

/-- Includes the non-strict and strict variants for a single comparison. -/
def MovesRight (c : ι) (L without withAnswer : UpperState ι → ℝ) : Prop :=
  (Separates (· ≤ ·) c L → holdsShare without c ≤ holdsShare withAnswer c) ∧
  (Separates (· < ·) c L → 0 < holdsShare without c → holdsShare without c < 1 →
    holdsShare without c < holdsShare withAnswer c)

theorem compare_linked (prior : Belief (UpperState ι)) (c : ι) (linked L : UpperState ι → ℝ)
    (hl : ∀ s, 0 ≤ linked s) (he : 0 < evidence prior.p linked)
    (ha : 0 < evidence (reweight prior.p linked) L) :
    MovesRight c L (reweight prior.p linked) (reweight prior.p (fun s => linked s * L s)) := by
  rw [← reweight_product prior.p linked L he ha]
  exact ⟨share_nondecrease (linkedBelief prior linked hl he) c L ha,
    share_increase (linkedBelief prior linked hl he) c L ha⟩

section Record
variable [Nonempty ι]

local instance : Nonempty (UpperObservation ι) := ⟨Classical.choice ‹Nonempty ι›, .holds, false⟩
local instance : Nonempty (OperatorOutcome ι) := ⟨Classical.choice ‹Nonempty ι›, .holds⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (ReplyN ι) := ⟨Fintype.card_ne_zero⟩
local notation "NTag" => Fintype.card (Tagged (UpperObservationN ι) (ReplyN ι))

noncomputable def answerIndex (c : ι) : Fin (ReplyN ι) :=
  (outcomeNumbering (ι := ι) false).symm (c, .holds)

noncomputable def answerTag (R : LifecycleRecord ι) (c : ι) : Fin NTag :=
  R.tagged.symm ⟨false, answerIndex c⟩

/-- A supplied answered step. `receipt` binds K to the *actual* soft receipt.
Its outside weights are exactly the point on (c, holds); approximate point
weights do not support this single-column theorem. The linked weights are
read unchanged; the final receipt field is not used by inference. -/
structure AnsweredStep (R : LifecycleRecord ι) (t : Fin 2) (c : ι) where
  K : Fin (UpperStateN ι) → Fin NTag → ℝ
  linked : Fin (UpperObservationN ι) → ℝ
  learning : Fin (WholeN ι) → ℝ
  receipt : R.core.rcv t = some (.soft _ K
    (fun i => match R.tagged i with
      | ⟨true, o⟩ => linked o
      | ⟨false, o⟩ => if o = answerIndex c then 1 else 0) learning)

namespace AnsweredStep
variable {R : LifecycleRecord ι} {t : Fin 2} {c : ι} (A : AnsweredStep R t c)

noncomputable def column (s : UpperState ι) : ℝ :=
  A.K (Fintype.equivFin _ s) (answerTag R c)

noncomputable def weights (answer : Bool) (i : Fin NTag) : ℝ :=
  match R.tagged i with
  | ⟨true, o⟩ => A.linked o
  | ⟨false, o⟩ => if answer ∧ o = answerIndex c then 1 else 0

noncomputable def likelihood (answer : Bool) (s : UpperState ι) : ℝ :=
  softLikelihood (fun z : UpperState ι => A.K (Fintype.equivFin _ z)) (A.weights answer) s

theorem answered_weights : A.weights true = (fun i => match R.tagged i with
    | ⟨true, o⟩ => A.linked o
    | ⟨false, o⟩ => if o = answerIndex c then 1 else 0) := by
  funext i
  unfold weights
  split <;> simp

/-- On the supplied record step this is exactly `StepRecord.likOf`, after
undoing the state numbering. -/
theorem receipt_likelihood (r : StepRecord (UpperPolicyN ι) (UpperStateN ι)
    (WholeN ι) (UpperActionN ι) 1) :
    (R.core.rcv t).bind (fun rc => (r.likOf rc).map (fun f s => f (Fintype.equivFin _ s))) =
      some (A.likelihood true) := by
  rw [A.receipt]
  change some (fun s : UpperState ι => softLikelihood A.K _ (Fintype.equivFin _ s)) = _
  rw [← A.answered_weights]
  rfl

theorem likelihood_split : A.likelihood true = fun s => A.likelihood false s * A.column s := by
  funext s
  have expand (b : Bool) : A.likelihood b s =
      ∏ w : Tagged (UpperObservationN ι) (ReplyN ι),
        A.K (Fintype.equivFin _ s) (R.tagged.symm w) ^
          (match w with
           | ⟨true, o⟩ => A.linked o
           | ⟨false, o⟩ => if b ∧ o = answerIndex c then 1 else 0) := by
    simpa only [likelihood, softLikelihood, weights, Equiv.apply_symm_apply] using
      (R.tagged.symm.prod_comp (fun i => A.K (Fintype.equivFin _ s) i ^ A.weights b i)).symm
  rw [expand true, expand false]
  simp only [Fintype.prod_sigma, Fintype.prod_bool, Bool.false_eq_true, false_and, if_false,
    Real.rpow_zero, Finset.prod_const_one, mul_one, eq_self, true_and]
  congr 1
  exact softLikelihood_point (fun z : UpperState ι => fun o : Fin (ReplyN ι) =>
    A.K (Fintype.equivFin _ z) (R.tagged.symm ⟨false, o⟩)) (answerIndex c) s

/-- Exact validity, not tolerant validity, identifies the actual receipt
kernel with the before-counts recomputation. -/
theorem kernel_eq_raw (h : R.UpperValid) (ht : t ≤ R.core.stop) :
    A.K = fun s i => R.rawKernel s (R.tagged i) := by
  have H := A.receipt.symm.trans (h.receipt t ht)
  injection H with H
  injection H

theorem record_step (prior : Belief (UpperState ι)) (hl : ∀ s, 0 ≤ A.likelihood false s)
    (he : 0 < evidence prior.p (A.likelihood false))
    (ha : 0 < evidence (reweight prior.p (A.likelihood false)) A.column) :
    MovesRight c A.column (reweight prior.p (A.likelihood false)) (reweight prior.p (A.likelihood true)) := by
  rw [A.likelihood_split]
  exact compare_linked prior c (A.likelihood false) A.column hl he ha

end AnsweredStep

/-- Optional exact-cast witness for the column read by an answered step.
This does not change the real record and is not a producer contract. W4
owns serializing rational likelihoods. In particular, irrational seeds (e.g.
rows `(√2,1)` and `(1,√2)` for one candidate) remain valid model inputs. -/
structure RationalAnsweredColumn {R : LifecycleRecord ι} {t : Fin 2} {c : ι} (A : AnsweredStep R t c) where
  value : UpperState ι → ℚ
  casts : ∀ s, (value s : ℝ) = A.column s

namespace RationalAnsweredColumn
variable {R : LifecycleRecord ι} {t : Fin 2} {c : ι} {A : AnsweredStep R t c}

private def check (strict : Bool) (v : UpperState ι → ℚ) : Bool :=
  decide (∀ y n : UpperState ι, y.2 c = .holds → n.2 c = .fails →
    if strict then v n < v y else v n ≤ v y)

def checkSeparates (Q : RationalAnsweredColumn A) : Bool := check (c := c) false Q.value
def checkStrict (Q : RationalAnsweredColumn A) : Bool := check (c := c) true Q.value

theorem checkSeparates_iff (Q : RationalAnsweredColumn A) :
    Q.checkSeparates = true ↔ Separates (· ≤ ·) c A.column := by
  simp only [checkSeparates, check, Bool.false_eq_true, if_false, decide_eq_true_eq, Separates, ← Q.casts,
    Rat.cast_le]

theorem checkStrict_iff (Q : RationalAnsweredColumn A) :
    Q.checkStrict = true ↔ Separates (· < ·) c A.column := by
  simp only [checkStrict, check, eq_self, if_true, decide_eq_true_eq, Separates, ← Q.casts,
    Rat.cast_lt]

end RationalAnsweredColumn

/-- `none` means unavailable, not acceptance. -/
def checkStep {R : LifecycleRecord ι} {t : Fin 2} {c : ι} (A : AnsweredStep R t c) (strict : Bool)
    (column : Option (RationalAnsweredColumn A)) : Option Bool :=
  column.map (fun Q => if strict then Q.checkStrict else Q.checkSeparates)

theorem missing_column_unavailable {R : LifecycleRecord ι} {t : Fin 2} {c : ι}
    (A : AnsweredStep R t c) (strict : Bool) : checkStep A strict none = none := rfl


local notation "Kinds" => Outcomes (UpperObservationN ι) (ReplyN ι)
local instance (m : Bool) : Nonempty (Kinds m) := by
  cases m
  · exact inferInstanceAs (Nonempty (Fin (ReplyN ι)))
  · exact inferInstanceAs (Nonempty (Fin (UpperObservationN ι)))

/-- The normalized column of the current stock counts, before this trial's
learning. No seed hypothesis is imposed on a carried table. -/
noncomputable def stockColumn (k : KindCounts (Fin (UpperStateN ι)) Kinds) (c : ι)
    (s : UpperState ι) : ℝ := k.likelihood.A false (Fintype.equivFin _ s) (answerIndex c)

/-- Tagged stock soft likelihood at the optional outside join. The `some`
weights are those of a point receipt at lower mass one; `none` supplies zero
outside weight (`up_outside_optional_some` / `up_outside_optional_none`). -/
noncomputable def stockLikelihood {S : Type} [Fintype S]
    (link : Link (Fin (UpperObservationN ι)) S)
    (k : KindCounts (Fin (UpperStateN ι)) Kinds) (c : ι)
    (u : Fin (UpperObservationN ι) → ℝ) (answer : Bool) (s : UpperState ι) : ℝ :=
  softLikelihood (fun z : UpperState ι =>
    (outsideJoinOptional link).kernel k.likelihood.joint (Fintype.equivFin _ z))
    (fun w : Σ m, Kinds m => match w with
      | ⟨true, o⟩ => u o
      | ⟨false, o⟩ => if answer ∧ o = answerIndex c then 1 else 0) s

/-- `outsideOptional_passedTo_eq_direct` identifies the stock stream with
this direct input at active steps. For `none` or a supplied point at unit
lower mass the stock likelihood above therefore reads that very input. -/
theorem stock_input_likelihood {S : Type} [Fintype S]
    (link : Link (Fin (UpperObservationN ι)) S) (k : KindCounts (Fin (UpperStateN ι)) Kinds)
    (c : ι) (x : S → ℝ) (r : Option (Supplied (Fin (ReplyN ι)))) (answer : Bool)
    (hx : ∑ s, x s = 1)
    (hr : ∀ o, optionalOutsideVector r o = (if answer ∧ o = answerIndex c then 1 else 0))
    (s : UpperState ι) :
    stockLikelihood link k c (link.ascend x) answer s =
      softLikelihood (fun z : UpperState ι =>
        (outsideJoinOptional link).kernel k.likelihood.joint (Fintype.equivFin _ z))
        (fun w : Σ m, Kinds m => directOutsideUp link x r w.1 w.2) s := by
  unfold stockLikelihood
  congr 1
  funext ⟨m, o⟩
  cases m
  · change (if answer ∧ o = answerIndex c then 1 else 0) = (∑ s, x s) * optionalOutsideVector r o
    rw [hx, one_mul]
    exact (hr o).symm
  · rfl

theorem stock_likelihood_split {S : Type} [Fintype S]
    (link : Link (Fin (UpperObservationN ι)) S)
    (k : KindCounts (Fin (UpperStateN ι)) Kinds) (c : ι) (u : Fin (UpperObservationN ι) → ℝ) :
    stockLikelihood link k c u true = fun s => stockLikelihood link k c u false s * stockColumn k c s := by
  have hk (z : UpperState ι) (w : Σ m, Kinds m) :
      (outsideJoinOptional link).kernel k.likelihood.joint (Fintype.equivFin _ z) w =
        k.likelihood.A w.1 (Fintype.equivFin _ z) w.2 :=
    Modal.marginal_joint k.likelihood _ _ _
  funext s
  unfold stockLikelihood softLikelihood
  simp only [hk, Fintype.prod_sigma, Fintype.prod_bool, Bool.false_eq_true, false_and, if_false,
    Real.rpow_zero, Finset.prod_const_one, mul_one, eq_self, true_and]
  congr 1
  exact softLikelihood_point (fun z : UpperState ι => fun o : Fin (ReplyN ι) =>
    k.likelihood.A false (Fintype.equivFin _ z) o) (answerIndex c) s

theorem stock_step {S : Type} [Fintype S] (link : Link (Fin (UpperObservationN ι)) S)
    (k : KindCounts (Fin (UpperStateN ι)) Kinds) (c : ι) (u : Fin (UpperObservationN ι) → ℝ)
    (prior : Belief (UpperState ι)) (hl : ∀ s, 0 ≤ stockLikelihood link k c u false s)
    (he : 0 < evidence prior.p (stockLikelihood link k c u false))
    (ha : 0 < evidence (reweight prior.p (stockLikelihood link k c u false)) (stockColumn k c)) :
    MovesRight c (stockColumn k c) (reweight prior.p (stockLikelihood link k c u false))
      (reweight prior.p (stockLikelihood link k c u true)) := by
  rw [stock_likelihood_split]
  exact compare_linked prior c (stockLikelihood link k c u false) (stockColumn k c) hl he ha

open LifecycleUpperTransitions in
theorem stock_seed_column {M Bn : Type} [DecidableEq M] (P : Setup ι M Bn)
    (seed : OperatorSeed) (c : ι) (s : UpperState ι) :
    stockColumn (seedAC P seed) c s = operatorCount seed s (c, .holds) /
      ∑ o : OperatorOutcome ι, operatorCount seed s o := by
  dsimp [stockColumn, answerIndex, KindCounts.likelihood, KindCounts.aTotal, seedAC, upperKindCounts, kindA]
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  congr 1
  exact (outcomeNumbering (ι := ι) false).sum_comp (operatorCount seed s)

private theorem sum_truth (f : ClaimTruth → ℝ) : ∑ t, f t = f .holds + f .fails := by
  have h : (Finset.univ : Finset ClaimTruth) = {.holds, .fails} := by decide
  rw [h]
  simp

theorem seed_total (seed : OperatorSeed) (T : ℝ)
    (hT : ∀ t, seed.reply t .holds + seed.reply t .fails = T) (s : UpperState ι) :
    (∑ o : OperatorOutcome ι, operatorCount seed s o) = Fintype.card ι * T := by
  rw [Fintype.sum_prod_type]
  simp only [operatorCount, sum_truth, hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem equal_totals_separate {M Bn : Type} [DecidableEq M] (P : LifecycleUpperTransitions.Setup ι M Bn)
    (seed : OperatorSeed) (T : ℝ) (hT : ∀ t, seed.reply t .holds + seed.reply t .fails = T)
    (hdet : seed.reply .holds .fails * seed.reply .fails .holds <
      seed.reply .holds .holds * seed.reply .fails .fails) (c : ι) :
    Separates (· < ·) c (stockColumn (seedAC P seed) c) := by
  have hpos : 0 < T := by
    rw [← hT .holds]
    exact add_pos (seed.reply_pos _ _) (seed.reply_pos _ _)
  have hdet' : T * seed.reply .fails .holds < T * seed.reply .holds .holds := by
    nlinarith only [hdet, congrArg (fun x => x * seed.reply .fails .holds) (hT .holds),
      congrArg (fun x => x * seed.reply .holds .holds) (hT .fails)]
  intro y n hy hn
  rw [stock_seed_column, stock_seed_column, seed_total seed T hT, seed_total seed T hT]
  simp only [operatorCount, hy, hn]
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (Fintype.card_pos (α := ι))
  exact (div_lt_div_iff_of_pos_right (mul_pos hcard hpos)).mpr
    (lt_of_mul_lt_mul_left hdet' hpos.le)

def declaredSeed : OperatorSeed :=
  ⟨fun t r => match t, r with | .holds, .holds | .fails, .fails => 9 | _, _ => 1,
    by intro t r; cases t <;> cases r <;> norm_num⟩

theorem declared_seed_strict {M Bn : Type} [DecidableEq M] (P : LifecycleUpperTransitions.Setup ι M Bn)
    (c : ι) : Separates (· < ·) c (stockColumn (seedAC P declaredSeed) c) := by
  apply equal_totals_separate P declaredSeed 10
  · intro t; cases t <;> norm_num [declaredSeed]
  · norm_num [declaredSeed]

def declaredColumnQ (c : ι) (s : UpperState ι) : ℚ :=
  (if s.2 c = .holds then 9 else 1) / ((Fintype.card ι : ℚ) * 10)

theorem declared_column_cast {M Bn : Type} [DecidableEq M] (P : LifecycleUpperTransitions.Setup ι M Bn)
    (c : ι) (s : UpperState ι) : (declaredColumnQ c s : ℝ) = stockColumn (seedAC P declaredSeed) c s := by
  rw [stock_seed_column, seed_total declaredSeed 10 (by intro t; cases t <;> norm_num [declaredSeed])]
  simp only [declaredColumnQ, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat,
    operatorCount, declaredSeed]
  cases s.2 c <;> simp

/- The rational declared seed can supply a check witness only when the actual
receipt column is the seed column, not merely close to it. -/
def declaredWitness {R : LifecycleRecord ι} {t : Fin 2} {c : ι} (A : AnsweredStep R t c)
    {M Bn : Type} [DecidableEq M] (P : LifecycleUpperTransitions.Setup ι M Bn)
    (h : A.column = stockColumn (seedAC P declaredSeed) c) : RationalAnsweredColumn A :=
  ⟨declaredColumnQ c, fun s => h ▸ declared_column_cast P c s⟩

theorem declared_check_exact {R : LifecycleRecord ι} {t : Fin 2} {c : ι} (A : AnsweredStep R t c)
    {M Bn : Type} [DecidableEq M] (P : LifecycleUpperTransitions.Setup ι M Bn)
    (hv : R.UpperValid) (ht : t ≤ R.core.stop) (hb : R.before = seedAC P declaredSeed) :
    ∃ Q : RationalAnsweredColumn A, checkStep A true (some Q) = some true := by
  have hc : A.column = stockColumn (seedAC P declaredSeed) c := by
    funext s
    unfold AnsweredStep.column stockColumn
    rw [A.kernel_eq_raw hv ht]
    have htag : R.tagged (answerTag R c) = (⟨false, answerIndex c⟩ : Tagged _ _) :=
      R.tagged.apply_symm_apply _
    calc
      _ = R.rawKernel (Fintype.equivFin _ s) ⟨false, answerIndex c⟩ :=
        congrArg (R.rawKernel (Fintype.equivFin _ s)) htag
      _ = _ := by
        unfold OutsideKindRecord.Record.rawKernel
        rw [hb]
  let Q := declaredWitness A P hc
  exact ⟨Q, congrArg some (Q.checkStrict_iff.mpr (hc ▸ declared_seed_strict P c))⟩

end Record


private abbrev State := UpperState (Fin 2)
private abbrev Reply := OperatorOutcome (Fin 2)

private def cells : ClaimTruth → ClaimTruth → ℝ
  | .holds, .holds => 1
  | .holds, .fails => 1
  | .fails, .holds => 2
  | .fails, .fails => 3

private def seed : OperatorSeed := ⟨cells, by intro t r; cases t <;> cases r <;> norm_num [cells]⟩

theorem seed_separates : seed.reply .holds .fails * seed.reply .fails .holds <
    seed.reply .holds .holds * seed.reply .fails .fails := by
  norm_num [seed, cells]

private def yes : State := (1, fun i => if i = 0 then .holds else .fails)
private def no : State := (1, fun _ => .fails)
private theorem yes_ne_no : yes ≠ no := by
  intro h
  have e := congrArg (fun s : State => s.2 0) h
  simp [yes, no] at e

private noncomputable def replyK (s : State) (o : Reply) : ℝ :=
  operatorCount seed s o / ∑ r : Reply, operatorCount seed s r

/-- The counterexample's kernel is precisely the initial O3 outside kernel,
with the numbering removed. It does not depend on the linked setup. -/
theorem seed_kernel {M Bn : Type} [DecidableEq M]
    (P : LifecycleUpperTransitions.Setup (Fin 2) M Bn) (s : State) (o : Reply) :
    letI : ∀ m, Nonempty (Outcomes (UpperObservationN (Fin 2)) (ReplyN (Fin 2)) m) :=
      fun m => ⟨(outcomeNumbering (ι := Fin 2) m).symm
        (by cases m; exacts [(0, .holds), (0, .holds, false)])⟩
    (seedAC P seed).likelihood.A false (Fintype.equivFin State s)
      ((outcomeNumbering (ι := Fin 2) false).symm o) = replyK s o := by
  dsimp [KindCounts.likelihood, KindCounts.aTotal, seedAC, upperKindCounts, kindA, replyK]
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  congr 1
  exact (outcomeNumbering (ι := Fin 2) false).sum_comp (operatorCount seed s)

theorem record_seed_kernel {M Bn : Type} [DecidableEq M] {n₁ nP nO nU : ℕ}
    {below : RecLevel n₁} [NeZero (UpperObservationN (Fin 2))] [NeZero (ReplyN (Fin 2))]
    (P : LifecycleUpperTransitions.Setup (Fin 2) M Bn)
    (R : Record below (UpperObservationN (Fin 2)) (ReplyN (Fin 2)) nP (UpperStateN (Fin 2)) nO nU)
    (h : R.before = seedAC P seed) (s : State) (o : Reply) :
    R.rawKernel (Fintype.equivFin State s)
      ⟨false, (outcomeNumbering (ι := Fin 2) false).symm o⟩ = replyK s o := by
  unfold Record.rawKernel
  rw [h]
  exact seed_kernel P s o

theorem same_linked_counts {M Bn : Type} [DecidableEq M] (counts : UpperCounts)
    (F : UpperField (Fin 2) M Bn) (o : UpperObservation (Fin 2)) :
    aCount counts F o yes = aCount counts F o no := by
  have h : outcomeOf F yes = outcomeOf F no := by
    have hy : delivered F yes.2 (F.mission 1) = false := by
      unfold delivered
      rw [decide_eq_false_iff_not]
      intro hd
      have := hd 1 rfl
      have ht : yes.2 1 = .fails := by decide
      rw [ht] at this
      cases this
    have hn : delivered F no.2 (F.mission 1) = false := by
      unfold delivered
      rw [decide_eq_false_iff_not]
      intro hd
      have := hd 1 rfl
      simp [no] at this
    simp [outcomeOf, show yes.1 = 1 from rfl, show no.1 = 1 from rfl,
      show yes.2 1 = .fails by decide, show no.2 1 = .fails from rfl, hy, hn]
  simp only [aCount, h]

private noncomputable def factor (r : Option (Supplied Reply)) (s : State) : ℝ :=
  softLikelihood replyK (optionalOutsideVector r) s

private theorem factor_none (s : State) : factor none s = 1 := by
  simp [factor, optionalOutsideVector, softLikelihood]

private theorem factor_some (s : State) (o : Reply) :
    factor (some (answerSupplied o)) s = replyK s o :=
  softLikelihood_point replyK o s

private theorem truth_sum (f : ClaimTruth → ℝ) : ∑ t, f t = f .holds + f .fails := by
  have h : (Finset.univ : Finset ClaimTruth) = {.holds, .fails} := by decide
  rw [h]
  simp

private theorem kernel_yes_holds : replyK yes (0, .holds) = 1 / 7 := by
  norm_num [replyK, Fintype.sum_prod_type, Fin.sum_univ_two, truth_sum, operatorCount, seed, cells, yes]
private theorem kernel_no_holds : replyK no (0, .holds) = 2 / 10 := by
  norm_num [replyK, Fintype.sum_prod_type, Fin.sum_univ_two, truth_sum, operatorCount, seed, cells, no]
private theorem kernel_yes_fails : replyK yes (0, .fails) = 1 / 7 := by
  norm_num [replyK, Fintype.sum_prod_type, Fin.sum_univ_two, truth_sum, operatorCount, seed, cells, yes]
private theorem kernel_no_fails : replyK no (0, .fails) = 3 / 10 := by
  norm_num [replyK, Fintype.sum_prod_type, Fin.sum_univ_two, truth_sum, operatorCount, seed, cells, no]

private def twoMass (x y : ℝ) (s : State) : ℝ := if s = yes then x else if s = no then y else 0

private theorem twoMass_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (s : State) :
    0 ≤ twoMass x y s := by unfold twoMass; split <;> first | exact hx | split <;> simp_all

private theorem sum_split {f : State → ℝ} (hf : ∀ s, s ≠ yes → s ≠ no → f s = 0) :
    ∑ s, f s = f yes + f no := by
  calc
    _ = ∑ s ∈ ({yes, no} : Finset State), f s := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro s _ hs
      have h : s ≠ yes ∧ s ≠ no := by simpa using hs
      exact hf s h.1 h.2
    _ = _ := by simp [yes_ne_no]

private theorem sum_two (x y : ℝ) : ∑ s, twoMass x y s = x + y := by
  rw [sum_split (fun s hs ht => by simp [twoMass, hs, ht])]
  simp [twoMass, yes_ne_no.symm]

private theorem share_two (x y : ℝ) : holdsShare (twoMass x y) 0 = x := by
  unfold holdsShare
  rw [sum_split (fun s hs ht => by simp [twoMass, hs, ht])]
  have hyes : yes.2 0 = .holds := rfl
  have hno : no.2 0 = .fails := rfl
  simp [hyes, hno, twoMass]

/-- Positive-evidence branch of the soft filtered update after factoring out
 the linked likelihood (constant on this prior's support). -/
private noncomputable def filtered (q : State → ℝ) (r : Option (Supplied Reply)) (s : State) : ℝ :=
  factor r s * q s / ∑ z, factor r z * q z

private theorem update_two (x y : ℝ) (r : Option (Supplied Reply)) :
    filtered (twoMass x y) r =
      twoMass (factor r yes * x / (factor r yes * x + factor r no * y))
        (factor r no * y / (factor r yes * x + factor r no * y)) := by
  unfold filtered
  rw [sum_split (fun s hs ht => by simp [twoMass, hs, ht])]
  funext s
  by_cases hs : s = yes
  · subst s; simp [twoMass, yes_ne_no.symm]
  · by_cases ht : s = no
    · subst s; simp [twoMass, yes_ne_no.symm]
    · simp [twoMass, hs, ht]

/-- The tagged structure of the exact soft receipt, before finite numbering. -/
private noncomputable def taggedFactor {L : Type} [Fintype L]
    (A : State → L → ℝ) (u : L → ℝ) (r : Option (Supplied Reply)) (s : State) : ℝ :=
  softLikelihood
    (fun z w => match w with
      | ⟨true, o⟩ => A z o
      | ⟨false, o⟩ => replyK z o)
    (fun (w : Σ m, Two L Reply m) => match w with
      | ⟨true, o⟩ => u o
      | ⟨false, o⟩ => optionalOutsideVector r o) s

private theorem tagged_split {L : Type} [Fintype L] (A : State → L → ℝ) (u : L → ℝ)
    (r : Option (Supplied Reply)) (s : State) :
    taggedFactor A u r s = softLikelihood A u s * factor r s := by
  unfold taggedFactor softLikelihood
  rw [Fintype.prod_sigma, Fintype.prod_bool]
  rfl

/-- The tagged record likelihood induces exactly the update used in the
witnesses, for any unchanged linked input with common positive evidence on
the two states (in particular the O3 linked likelihood from same_linked_counts). -/
theorem actual_tagged_filter {L : Type} [Fintype L] (A : State → L → ℝ) (u : L → ℝ)
    (h : softLikelihood A u no = softLikelihood A u yes) (hp : 0 < softLikelihood A u yes)
    (x y : ℝ) (r : Option (Supplied Reply)) (s : State) :
    taggedFactor A u r s * twoMass x y s /
      (∑ z, taggedFactor A u r z * twoMass x y z) = filtered (twoMass x y) r s := by
  have scale (z : State) : taggedFactor A u r z * twoMass x y z =
      softLikelihood A u yes * (factor r z * twoMass x y z) := by
    rw [tagged_split, mul_assoc]
    by_cases hz : z = yes
    · subst z; rfl
    · by_cases ht : z = no
      · subst z; rw [h]
      · simp [twoMass, hz, ht]
  simp only [scale, ← Finset.mul_sum, mul_div_mul_left _ _ hp.ne', filtered]

private noncomputable def prior₀ : Belief State :=
  ⟨twoMass (1/2) (1/2), twoMass_nonneg (by norm_num) (by norm_num), by rw [sum_two]; norm_num⟩

theorem answer_lowers_share :
    holdsShare (filtered prior₀.p (some (answerSupplied (0, .holds)))) 0 = 5 / 12 ∧
    holdsShare (filtered prior₀.p none) 0 = 1 / 2 ∧
    holdsShare (filtered prior₀.p (some (answerSupplied (0, .holds)))) 0 <
      holdsShare (filtered prior₀.p none) 0 := by
  change holdsShare (filtered (twoMass _ _) _) _ = _ ∧ _
  simp only [prior₀, update_two, factor_some, factor_none, kernel_yes_holds, kernel_no_holds, share_two]
  norm_num

private noncomputable def prior₁ : Belief State :=
  ⟨twoMass (63/73) (10/73), twoMass_nonneg (by norm_num) (by norm_num), by rw [sum_two]; norm_num⟩

theorem evidence_values :
    (∑ s, factor none s * prior₀.p s) = 1 ∧
    (∑ s, factor (some (answerSupplied (0, .holds))) s * prior₀.p s) = 6 / 35 ∧
    (∑ s, factor (some (answerSupplied (0, .fails))) s * prior₁.p s) = 12 / 73 := by
  have eq (x y : ℝ) (r : Option (Supplied Reply)) :
      (∑ s, factor r s * twoMass x y s) = factor r yes * x + factor r no * y := by
    rw [sum_split (fun s hs ht => by simp [twoMass, hs, ht])]
    simp [twoMass, yes_ne_no.symm]
  simp only [prior₀, prior₁]
  rw [eq, eq, eq]
  simp only [factor_none, factor_some,
    kernel_yes_holds, kernel_no_holds, kernel_yes_fails, kernel_no_fails]
  norm_num

private theorem credit_eq :
    filtered prior₁.p (some (answerSupplied (0, .fails))) = twoMass (3/4) (1/4) := by
  simp only [prior₁, update_two, factor_some, kernel_yes_fails, kernel_no_fails]
  norm_num

/-- Feed the single-step smoother to the actual kind-count learner. At
stop zero, the smoother is the filtered posterior because every policy has
the same initial prior and no successor observation is used. -/
private noncomputable def learned {M Bn : Type} [DecidableEq M] (counts : UpperCounts)
    (F : UpperField (Fin 2) M Bn) (u : UpperObservation (Fin 2) → ℝ) (hu : ∀ o, 0 ≤ u o) :=
  ((upperKindCounts counts F seed).forget declaredRates).learn 0 1 (by norm_num)
    (fun _ m => match m with | true => u | false => answerVector (0, .fails))
    (by intro t m o; cases m; exacts [answerVector_nonneg _ _, hu o])
    (fun _ s => filtered prior₁.p (some (answerSupplied (0, .fails))) s)
    (by intro t s; rw [credit_eq]; exact twoMass_nonneg (by norm_num) (by norm_num) s)

private theorem learned_cell {M Bn : Type} [DecidableEq M] (counts : UpperCounts)
    (F : UpperField (Fin 2) M Bn) (u : UpperObservation (Fin 2) → ℝ) (hu : ∀ o, 0 ≤ u o)
    (s : State) (r : ClaimTruth) :
    (learned counts F u hu).a false s (0, r) =
      operatorCount seed s (0, r) + answerVector (0, .fails) ((0 : Fin 2), r) * twoMass (3/4) (1/4) s := by
  simp [learned, KindCounts.learn, KindCounts.forget, upperKindCounts, kindA, credit_eq,
    declaredRates, ForgetRate.one]

theorem one_credit_reverses_separation {M Bn : Type} [DecidableEq M] (counts : UpperCounts)
    (F : UpperField (Fin 2) M Bn) (u : UpperObservation (Fin 2) → ℝ) (hu : ∀ o, 0 ≤ u o) :
    (learned counts F u hu).a false yes (0, .holds) * (learned counts F u hu).a false no (0, .fails) <
    (learned counts F u hu).a false yes (0, .fails) * (learned counts F u hu).a false no (0, .holds) := by
  have h : no ≠ yes := yes_ne_no.symm
  simp only [learned_cell]
  have hy : yes.2 0 = .holds := by decide
  have hn : no.2 0 = .fails := rfl
  norm_num [operatorCount, hy, hn, seed, cells, answerVector, twoMass, h,
    show ClaimTruth.holds ≠ ClaimTruth.fails by decide]

private noncomputable def independent (s : State) : ℝ := if s.1 = 1 then 1/4 else 0

private theorem sum_states (f : State → ℝ) :
    (∑ s, f s) = ∑ i : Fin 2, ∑ a : ClaimTruth, ∑ b : ClaimTruth, f (i, ![a,b]) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (finTwoArrowEquiv ClaimTruth).symm.sum_comp (fun t => f (i, t)), Fintype.sum_prod_type]
  rfl

private theorem independent_mass (a b : ClaimTruth) :
    (∑ s : State, if s.2 0 = a ∧ s.2 1 = b then independent s else 0) = 1/4 := by
  cases a <;> cases b <;> norm_num [sum_states, Fin.sum_univ_two, truth_sum, independent,
    show ClaimTruth.holds ≠ ClaimTruth.fails by decide, show ClaimTruth.fails ≠ ClaimTruth.holds by decide]

/-- At the linked-only belief the two truths are independent and each is
fair. Full-alphabet normalization alone moves candidate 1 when reading a
point answer about candidate 0. -/
theorem other_share_moves_independently :
    (∀ a b, (∑ s : State, if s.2 0 = a ∧ s.2 1 = b then independent s else 0) = 1/4) ∧
    holdsShare independent 1 = 1/2 ∧
    holdsShare (reweight independent (fun s => replyK s (0, .holds))) 1 = 25/41 := by
  refine ⟨independent_mass, ?_, ?_⟩
  · unfold holdsShare
    rw [sum_states]
    norm_num [Fin.sum_univ_two, truth_sum, independent, show Fintype.card ClaimTruth = 2 by decide,
      show ClaimTruth.fails ≠ ClaimTruth.holds by decide]
  · have ev : evidence independent (fun s => replyK s (0, .holds)) = 123/560 := by
      unfold evidence
      rw [sum_states]
      norm_num [independent, replyK, Fin.sum_univ_two,
        truth_sum, Fintype.sum_prod_type, operatorCount, seed, cells]
    unfold holdsShare
    rw [sum_states]
    simp only [reweight, ev]
    norm_num [independent, replyK, Fin.sum_univ_two,
      truth_sum, Fintype.sum_prod_type, operatorCount, seed, cells,
      show ClaimTruth.fails ≠ ClaimTruth.holds by decide]

#print axioms share_nondecrease
#print axioms share_increase
#print axioms share_change
#print axioms AnsweredStep.receipt_likelihood
#print axioms AnsweredStep.kernel_eq_raw
#print axioms AnsweredStep.record_step
#print axioms RationalAnsweredColumn.checkSeparates_iff
#print axioms RationalAnsweredColumn.checkStrict_iff
#print axioms missing_column_unavailable
#print axioms stock_input_likelihood
#print axioms stock_step
#print axioms equal_totals_separate
#print axioms declared_seed_strict
#print axioms declared_column_cast
#print axioms declared_check_exact
#print axioms other_share_moves_independently
#print axioms seed_separates
#print axioms seed_kernel
#print axioms record_seed_kernel
#print axioms same_linked_counts
#print axioms actual_tagged_filter
#print axioms answer_lowers_share
#print axioms evidence_values
#print axioms one_credit_reverses_separation

end DarkTower.WarMachine.LifecycleUpperAnswerMonotone
