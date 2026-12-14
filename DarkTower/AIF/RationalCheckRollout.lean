import DarkTower.AIF.RationalCheck

/-!
# The check of a step record, second version: the terms of `G` are the rollout

Diagram queue DQ11 (`futon2 wm-defproject.clj`); design read by claude-11
(whistles r37 D4, r40, 2026-12-14). `RationalCheck` checks every clause of
`StepRecord.Valid` but three: that the recorded risk, ambiguity and novelty
are the ones rolled out from the recorded belief through the recorded model
(`GValid.risk_eq`, `ambiguity_eq`, `novelty_eq`). This module checks those.

* `QRollout`: **what the producer stores beside the step**: the logarithm of
  each entry of the likelihood (`logA`), of each preference (`logC`), and of
  each outcome predicted under each policy at each later step (`logPred`).
* `QStepRecord.qpredState`, `qpredOutcome`: the rollout over the rationals.
  It is exact: `predState_cast`, `predOutcome_cast`.
* `qnovelty`, `qambiguity`, `qrisk`: the three terms computed by rational
  arithmetic, the last two with the stored logarithms in place of the real
  ones.
* `qambiguitySlack`, `qriskSlack`: **the cost of the stored logarithms,
  computed by the check**. A logarithm known to `δl` moves the ambiguity by at
  most `δl` times `Σ |predicted state| · Σ |A|` and the risk by at most `2·δl`
  times `Σ |predicted outcome|` (two logarithms per term). For distributions
  these sums are the number of steps left, so this is claude-11's estimate
  (r37) of `δ` and `2δ` per step.
* `QRolloutValid δ δl n w`: the stored logarithms are certified at `δl`
  (`LogCert`; an entry that is 0 needs none), and for each policy with a
  belief each recorded term is within `δ·β` of the computed one **after the
  slack is added**. So a producer whose logarithms are too loose for its `δ`
  fails the check; the theorem's constant does not grow with the horizon.
* `ambiguityOf_close`, `riskOf_close`, `noveltyOf_cast`: the computed terms
  against the real rollout.
* `check2 δ δl n w := decide (QValid δ n ∧ QRolloutValid δ δl n w)` and
  **`check2_sound`: a record that passes is `StepRecord.Valid` at `3δ`.**
* `QSmallest`: the smallest record passes (`check2_step`). The same record
  with risk 1 and `G` 1 passes version 1 and is refused by version 2
  (`check_wrongRisk`, `check2_wrongRisk`): this is the case `RationalCheck`'s
  header declared.
* `QTwoOutcomes`: a record with one action left, two outcomes predicted at
  one half each, and preferences 1/4 and 3/4. Its ambiguity is `ln 2` and its
  risk is `½ ln 2 + ½ ln (2/3)`, so the certificates of all three stored
  logarithms and both slacks take part (`check2_step`, `step_valid`); the
  same record with the ambiguity left at 0 is refused (`check2_wrong`).

## Declared

* `check2` is for a step that observed an outcome. `RationalCheckTrial`
  checks the record of a trial, with its stop and steps that received
  nothing; a soft step, two levels and the per-kind tables (`RunRecord`) have
  no rational check.
* `logPred` is indexed by the step of the trial; only the entries for the
  steps after this one are read.
* For a record of real size the kernel may be too slow to reduce the check;
  then it is run by evaluation, which is not a proof. The implication
  `check2 = true → Valid` is always a theorem.
-/

namespace DarkTower.AIF

open scoped BigOperators

/-- **The logarithms a producer stores beside a step**, so that the terms of
`G` can be checked by rational arithmetic. -/
structure QRollout (nP nS nO H : ℕ) where
  /-- `ln A s o`; read only where `A s o ≠ 0`. -/
  logA : Fin nS → Fin nO → ℚ
  /-- `ln C τ o`. -/
  logC : Fin (H + 1) → Fin nO → ℚ
  /-- The logarithm of the outcome predicted at step `τ` under policy `p`;
  read only for the steps after this one and where the prediction is not 0. -/
  logPred : Fin nP → Fin (H + 1) → Fin nO → ℚ

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (r : QStepRecord nP nS nO nU H)

/-! ### The rollout over the rationals -/

/-- `StepRecord.predState` over the rationals. -/
def qpredState (p : Fin nP) (b : Fin nS → ℚ) : ℕ → Fin nS → ℚ
  | 0 => b
  | k + 1 => fun s' =>
      if h : r.step.val + k < H then
        ∑ s, qpredState p b k s * r.B (r.policy p ⟨r.step.val + k, h⟩) s s'
      else qpredState p b k s'

/-- `StepRecord.predOutcome` over the rationals. -/
def qpredOutcome (p : Fin nP) (b : Fin nS → ℚ) (k : ℕ) (o : Fin nO) : ℚ :=
  ∑ s, r.qpredState p b k s * r.A s o

/-- The rollout is exact. -/
theorem predState_cast (p : Fin nP) (b : Fin nS → ℚ) :
    ∀ (k : ℕ) (s : Fin nS), r.toReal.predState p (castV b) k s = (r.qpredState p b k s : ℝ)
  | 0, _ => rfl
  | k + 1, s' => by
      show (if h : r.step.val + k < H then
          ∑ s, r.toReal.predState p (castV b) k s *
            (r.B (r.policy p ⟨r.step.val + k, h⟩) s s' : ℝ)
        else r.toReal.predState p (castV b) k s') = _
      simp only [qpredState]
      split_ifs with h
      · push_cast
        exact Finset.sum_congr rfl fun s _ => by rw [predState_cast p b k s]
      · exact predState_cast p b k s'

theorem predOutcome_cast (p : Fin nP) (b : Fin nS → ℚ) (k : ℕ) (o : Fin nO) :
    r.toReal.predOutcome p (castV b) k o = (r.qpredOutcome p b k o : ℝ) := by
  unfold StepRecord.predOutcome qpredOutcome
  push_cast
  exact Finset.sum_congr rfl fun s _ => by rw [predState_cast]; rfl

/-! ### The three terms, computed -/

variable (w : QRollout nP nS nO H)

/-- Novelty, computed. It has no logarithm, so it is exact. -/
def qnovelty (p : Fin nP) (b : Fin nS → ℚ) : ℚ :=
  ∑ k : Fin (H - r.step.val), ∑ s,
    r.qpredState p b (k.val + 1) s * ∑ o, r.A s o * r.W o s

/-- Ambiguity, computed with the stored logarithms of the likelihood. -/
def qambiguity (p : Fin nP) (b : Fin nS → ℚ) : ℚ :=
  ∑ k : Fin (H - r.step.val), ∑ s,
    r.qpredState p b (k.val + 1) s * (-∑ o, r.A s o * w.logA s o)

/-- What the stored logarithms can move the ambiguity by, per unit of their
tolerance. -/
def qambiguitySlack (p : Fin nP) (b : Fin nS → ℚ) : ℚ :=
  ∑ k : Fin (H - r.step.val), ∑ s,
    |r.qpredState p b (k.val + 1) s| * ∑ o, |r.A s o|

/-- Risk, computed with the stored logarithms of the predicted outcomes and
of the preferences. -/
def qrisk (p : Fin nP) (b : Fin nS → ℚ) : ℚ :=
  ∑ k : Fin (H - r.step.val), ∑ o,
    r.qpredOutcome p b (k.val + 1) o *
      (w.logPred p ⟨r.step.val + k.val + 1, by have := k.isLt; omega⟩ o -
        w.logC ⟨r.step.val + k.val + 1, by have := k.isLt; omega⟩ o)

/-- What the stored logarithms can move the risk by, per unit of twice their
tolerance. -/
def qriskSlack (p : Fin nP) (b : Fin nS → ℚ) : ℚ :=
  ∑ k : Fin (H - r.step.val), ∑ o, |r.qpredOutcome p b (k.val + 1) o|

theorem noveltyOf_cast (p : Fin nP) (b : Fin nS → ℚ) :
    r.toReal.noveltyOf p (castV b) = (r.qnovelty p b : ℝ) := by
  unfold StepRecord.noveltyOf qnovelty
  push_cast
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [predState_cast]
  rfl

/-- A difference of sums is bounded term by term. -/
theorem abs_sum_sub_sum_le {ι : Type*} (s : Finset ι) (f g c : ι → ℝ)
    (h : ∀ i ∈ s, |f i - g i| ≤ c i) : |∑ i ∈ s, f i - ∑ i ∈ s, g i| ≤ ∑ i ∈ s, c i := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

/-- One entry of the entropy of the likelihood, with a stored logarithm. -/
theorem entry_log_close {n : ℕ} {δl a l : ℚ} (h : a = 0 ∨ LogCert n δl l a) :
    |(a : ℝ) * Real.log a - (a : ℝ) * l| ≤ (δl : ℝ) * |(a : ℝ)| := by
  rcases h with h | h
  · subst h; simp
  · have := h.abs_log_sub_le
    rw [← mul_sub, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)

/-- One term of the risk, with two stored logarithms. -/
theorem term_log_close {n : ℕ} {δl q c lq lc : ℚ} (hq : q = 0 ∨ LogCert n δl lq q)
    (hc : LogCert n δl lc c) :
    |(q : ℝ) * Real.log ((q : ℝ) / c) - (q : ℝ) * ((lq : ℝ) - lc)| ≤
      2 * (δl : ℝ) * |(q : ℝ)| := by
  rcases hq with hq | hq
  · subst hq; simp
  · have a := hq.abs_log_sub_le
    have b := hc.abs_log_sub_le
    rw [Real.log_div hq.pos.ne' hc.pos.ne', ← mul_sub, abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_le] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- **The computed ambiguity is within the slack of the real rollout.** -/
theorem ambiguityOf_close {n : ℕ} {δl : ℚ}
    (hA : ∀ s o, r.A s o = 0 ∨ LogCert n δl (w.logA s o) (r.A s o))
    (p : Fin nP) (b : Fin nS → ℚ) :
    |r.toReal.ambiguityOf p (castV b) - (r.qambiguity w p b : ℝ)| ≤
      (δl : ℝ) * (r.qambiguitySlack p b : ℝ) := by
  unfold StepRecord.ambiguityOf qambiguity qambiguitySlack
  push_cast
  rw [Finset.mul_sum]
  refine abs_sum_sub_sum_le _ _ _ _ fun k _ => ?_
  rw [Finset.mul_sum]
  refine abs_sum_sub_sum_le _ _ _ _ fun s _ => ?_
  rw [predState_cast, ← mul_sub, abs_mul]
  have hent : |(-∑ o, r.toReal.A s o * Real.log (r.toReal.A s o)) -
      (-∑ o, (r.A s o : ℝ) * (w.logA s o : ℝ))| ≤ (δl : ℝ) * ∑ o, |(r.A s o : ℝ)| := by
    rw [neg_sub_neg, abs_sub_comm, Finset.mul_sum]
    refine abs_sum_sub_sum_le _ _ _ _ fun o _ => ?_
    exact entry_log_close (hA s o)
  calc |(r.qpredState p b (k.val + 1) s : ℝ)| *
        |(-∑ o, r.toReal.A s o * Real.log (r.toReal.A s o)) -
          (-∑ o, (r.A s o : ℝ) * (w.logA s o : ℝ))|
      ≤ |(r.qpredState p b (k.val + 1) s : ℝ)| * ((δl : ℝ) * ∑ o, |(r.A s o : ℝ)|) :=
        mul_le_mul_of_nonneg_left hent (abs_nonneg _)
    _ = (δl : ℝ) * (|(r.qpredState p b (k.val + 1) s : ℝ)| * ∑ o, |(r.A s o : ℝ)|) := by ring

/-- **The computed risk is within twice the slack of the real rollout.** -/
theorem riskOf_close {n : ℕ} {δl : ℚ}
    (hC : ∀ τ o, LogCert n δl (w.logC τ o) (r.C τ o))
    (p : Fin nP) (b : Fin nS → ℚ)
    (hP : ∀ (k : Fin (H - r.step.val)) (o : Fin nO),
      r.qpredOutcome p b (k.val + 1) o = 0 ∨
        LogCert n δl (w.logPred p ⟨r.step.val + k.val + 1, by have := k.isLt; omega⟩ o)
          (r.qpredOutcome p b (k.val + 1) o)) :
    |r.toReal.riskOf p (castV b) - (r.qrisk w p b : ℝ)| ≤
      2 * (δl : ℝ) * (r.qriskSlack p b : ℝ) := by
  unfold StepRecord.riskOf qrisk qriskSlack
  push_cast
  rw [Finset.mul_sum]
  refine abs_sum_sub_sum_le _ _ _ _ fun k _ => ?_
  rw [Finset.mul_sum]
  refine abs_sum_sub_sum_le _ _ _ _ fun o _ => ?_
  rw [predOutcome_cast]
  exact term_log_close (hP k o) (hC _ o)

/-! ### The clauses and the check -/

/-- **The rollout clauses over the rationals**: the stored logarithms are
certified at `δl`, and each recorded term is within `δ·β` of the computed one
once the cost of the stored logarithms is added. -/
def QRolloutValid (δ δl : ℚ) (n : ℕ) : Prop :=
  0 ≤ δl ∧
  (∀ s o, r.A s o = 0 ∨ LogCert n δl (w.logA s o) (r.A s o)) ∧
  (∀ τ o, LogCert n δl (w.logC τ o) (r.C τ o)) ∧
  (∀ p, ∀ b ∈ r.belief p, ∀ (k : Fin (H - r.step.val)) (o : Fin nO),
    r.qpredOutcome p b (k.val + 1) o = 0 ∨
      LogCert n δl (w.logPred p ⟨r.step.val + k.val + 1, by have := k.isLt; omega⟩ o)
        (r.qpredOutcome p b (k.val + 1) o)) ∧
  (∀ p, ∀ b ∈ r.belief p,
    |(r.risk p).value - r.qrisk w p b| + 2 * δl * r.qriskSlack p b ≤ δ * r.beta) ∧
  (∀ p, ∀ b ∈ r.belief p,
    |(r.ambiguity p).value - r.qambiguity w p b| + δl * r.qambiguitySlack p b ≤ δ * r.beta) ∧
  (∀ p, ∀ b ∈ r.belief p, |(r.novelty p).value - r.qnovelty p b| ≤ δ * r.beta)

instance (δ δl : ℚ) (n : ℕ) : Decidable (r.QRolloutValid w δ δl n) := by
  unfold QRolloutValid; infer_instance

/-- **The check, second version**: version 1 and the rollout clauses. -/
def check2 (δ δl : ℚ) (n : ℕ) : Bool := decide (r.QValid δ n ∧ r.QRolloutValid w δ δl n)

/-- **The rollout clauses give the three clauses of `GValid` they stand
for**, at three times the tolerance. -/
theorem rollout_sound {δ δl : ℚ} {n : ℕ} (hδ : 0 ≤ δ) (hβ : 0 < r.beta)
    (h : r.QRolloutValid w δ δl n) :
    (∀ p b, r.toReal.belief p = some b →
      |(r.toReal.risk p).value - r.toReal.riskOf p b| ≤ 3 * (δ : ℝ) * r.toReal.beta) ∧
    (∀ p b, r.toReal.belief p = some b →
      |(r.toReal.ambiguity p).value - r.toReal.ambiguityOf p b| ≤
        3 * (δ : ℝ) * r.toReal.beta) ∧
    (∀ p b, r.toReal.belief p = some b →
      |(r.toReal.novelty p).value - r.toReal.noveltyOf p b| ≤ 3 * (δ : ℝ) * r.toReal.beta) := by
  obtain ⟨hδl, hA, hC, hP, hrisk, hamb, hnov⟩ := h
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hβ' : (0 : ℝ) < (r.beta : ℝ) := by exact_mod_cast hβ
  have hle : (δ : ℝ) * (r.beta : ℝ) ≤ 3 * (δ : ℝ) * (r.beta : ℝ) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro p b hb
    obtain ⟨b', hb', rfl⟩ := map_castV_eq_some hb
    have c1 := r.riskOf_close w hC p b' (hP p b' hb')
    have c2 : |((r.risk p).value : ℝ) - (r.qrisk w p b' : ℝ)| +
        2 * (δl : ℝ) * (r.qriskSlack p b' : ℝ) ≤ (δ : ℝ) * (r.beta : ℝ) := by
      exact_mod_cast hrisk p b' hb'
    show |((r.risk p).value : ℝ) - r.toReal.riskOf p (castV b')| ≤ 3 * (δ : ℝ) * (r.beta : ℝ)
    rw [abs_le] at c1 ⊢
    have c4 := neg_abs_le (((r.risk p).value : ℝ) - (r.qrisk w p b' : ℝ))
    have c5 := le_abs_self (((r.risk p).value : ℝ) - (r.qrisk w p b' : ℝ))
    constructor <;> linarith [c1.1, c1.2]
  · intro p b hb
    obtain ⟨b', hb', rfl⟩ := map_castV_eq_some hb
    have c1 := r.ambiguityOf_close w hA p b'
    have c2 : |((r.ambiguity p).value : ℝ) - (r.qambiguity w p b' : ℝ)| +
        (δl : ℝ) * (r.qambiguitySlack p b' : ℝ) ≤ (δ : ℝ) * (r.beta : ℝ) := by
      exact_mod_cast hamb p b' hb'
    show |((r.ambiguity p).value : ℝ) - r.toReal.ambiguityOf p (castV b')| ≤
      3 * (δ : ℝ) * (r.beta : ℝ)
    rw [abs_le] at c1 ⊢
    have c4 := neg_abs_le (((r.ambiguity p).value : ℝ) - (r.qambiguity w p b' : ℝ))
    have c5 := le_abs_self (((r.ambiguity p).value : ℝ) - (r.qambiguity w p b' : ℝ))
    constructor <;> linarith [c1.1, c1.2]
  · intro p b hb
    obtain ⟨b', hb', rfl⟩ := map_castV_eq_some hb
    have c2 : |((r.novelty p).value : ℝ) - (r.qnovelty p b' : ℝ)| ≤ (δ : ℝ) * (r.beta : ℝ) := by
      exact_mod_cast hnov p b' hb'
    show |((r.novelty p).value : ℝ) - r.toReal.noveltyOf p (castV b')| ≤
      3 * (δ : ℝ) * (r.beta : ℝ)
    rw [noveltyOf_cast]
    exact c2.trans hle

/-- **A record that passes the second version of the check is valid at three
times the check's tolerance.** -/
theorem check2_sound {δ δl : ℚ} {n : ℕ} (h : r.check2 w δ δl n = true) :
    r.toReal.Valid (3 * (δ : ℝ)) := by
  obtain ⟨hv, hroll⟩ := of_decide_eq_true h
  obtain ⟨hrisk, hamb, hnov⟩ := r.rollout_sound w hv.1 hv.2.2.2.2.2.1.2.1 hroll
  exact (r.check_sound (decide_eq_true hv)).valid hrisk hamb hnov

end QStepRecord

/-! ## The second version run on the smallest record -/

namespace QSmallest

/-- The stored logarithms of the smallest record: every one is `ln 1 = 0`. -/
def logs : QRollout 1 1 1 0 where
  logA := fun _ _ => 0
  logC := fun _ _ => 0
  logPred := fun _ _ _ => 0

/-- The smallest record with risk 1 and `G` 1. Its terms sum to its `G`, and
they are not the rollout: no step is left, so the rollout is 0. -/
def wrongRisk : QStepRecord 1 1 1 1 0 :=
  { step with risk := fun _ => ⟨1, .computed⟩, G := fun _ => 1 }

/-- **The second version passes the smallest record.** -/
theorem check2_step : step.check2 logs (1 / 100) (1 / 100) 4 = true := by decide +kernel

/-- **Version 1 passes the record with the wrong risk** -/
theorem check_wrongRisk : wrongRisk.check (1 / 100) 4 = true := by decide +kernel

/-- **and the second version refuses it.** -/
theorem check2_wrongRisk : wrongRisk.check2 logs (1 / 100) (1 / 100) 4 = false := by
  decide +kernel

/-- So the smallest record is valid at 3/100, with nothing left out. -/
theorem step_valid2 : step.toReal.Valid (3 * ((1 / 100 : ℚ) : ℝ)) :=
  step.check2_sound logs check2_step

end QSmallest

/-! ## A record whose ambiguity is `ln 2` -/

namespace QTwoOutcomes

/-- `ln (1/2)` to four places. -/
def lnHalf : ℚ := -6931 / 10000

/-- `ln (1/4)` to four places. -/
def lnQuarter : ℚ := -13863 / 10000

/-- `ln (3/4)` to four places. -/
def lnThreeQuarters : ℚ := -2877 / 10000

/-- The preferences: 1/4 for outcome 0 and 3/4 for outcome 1. -/
def pref (o : Fin 2) : ℚ := if o = 0 then 1 / 4 else 3 / 4

/-- The risk of the step left, with the stored logarithms:
`½(ln ½ − ln ¼) + ½(ln ½ − ln ¾)`. -/
def riskQ : ℚ := 1439 / 10000

/-- One state, two outcomes at one half each, one policy with one action
left, at step 0, preferring outcome 1. The ambiguity of the step left is
`ln 2` and its risk `½ ln 2 + ½ ln (2/3)`. -/
def step : QStepRecord 1 1 2 1 1 where
  step := 0
  A := fun _ _ => 1 / 2
  B := fun _ _ _ => 1
  D := fun _ => 1
  W := fun _ _ => 0
  C := fun _ => pref
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ _ => 0
  obs := 0
  priorUnder := fun _ => some fun _ => 1
  FBefore := fun _ => some 0
  logEvidence := fun _ => some lnHalf
  belief := fun _ => some fun _ => 1
  F := fun _ => ⟨some (-lnHalf), .computed⟩
  risk := fun _ => ⟨riskQ, .computed⟩
  ambiguity := fun _ => ⟨-lnHalf, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => riskQ - lnHalf
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := fun _ => 1
  action := some 0
  handedDown := some fun _ => 1 / 2
  handedFirst := some fun _ => 1 / 2

/-- Its stored logarithms. -/
def logs : QRollout 1 1 2 1 where
  logA := fun _ _ => lnHalf
  logC := fun _ o => if o = 0 then lnQuarter else lnThreeQuarters
  logPred := fun _ _ _ => lnHalf

/-- The same record with the ambiguity left at 0 and `G` to match. -/
def wrong : QStepRecord 1 1 2 1 1 :=
  { step with ambiguity := fun _ => ⟨0, .computed⟩, G := fun _ => riskQ }

/-- The same record with the risk left at 0 and `G` to match. -/
def wrongRisk : QStepRecord 1 1 2 1 1 :=
  { step with risk := fun _ => ⟨0, .computed⟩, G := fun _ => -lnHalf }

#guard step.check2 logs (1 / 20) (1 / 50) 64
#guard wrong.check (1 / 20) 64
#guard !wrong.check2 logs (1 / 20) (1 / 50) 64
#guard wrongRisk.check (1 / 20) 64
#guard !wrongRisk.check2 logs (1 / 20) (1 / 50) 64

/-- **The second version passes it**: the logarithms are certified at 1/50
with 64 factors, and the clauses hold at 1/20. -/
theorem check2_step : step.check2 logs (1 / 20) (1 / 50) 64 = true := by decide +kernel

/-- **and refuses the record whose ambiguity is not the rollout.** -/
theorem check2_wrong : wrong.check2 logs (1 / 20) (1 / 50) 64 = false := by decide +kernel

/-- **and the record whose risk is not the rollout.** -/
theorem check2_wrongRisk : wrongRisk.check2 logs (1 / 20) (1 / 50) 64 = false := by
  decide +kernel

/-- So the record is valid at 3/20. -/
theorem step_valid : step.toReal.Valid (3 * ((1 / 20 : ℚ) : ℝ)) :=
  step.check2_sound logs check2_step

end QTwoOutcomes

end DarkTower.AIF

#print axioms DarkTower.AIF.QStepRecord.check2_sound
#print axioms DarkTower.AIF.QTwoOutcomes.check2_step
