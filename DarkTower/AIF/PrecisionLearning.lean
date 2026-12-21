import DarkTower.AIF.LikelihoodPrecision
import DarkTower.AIF.AddKind
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The likelihood precision of a trial

Diagram queue DQ15 (`futon2 wm-defproject.clj`); design by whistle with
claude-11 (r33, 2026-12-13). `LikelihoodPrecision` states the precision on
the likelihood, the rate after a trial (`Modal.precisionRate`) and when a
precision is settled. It leaves open where the update's inputs come from,
what the next trial uses, and that a settled precision need not exist. This
module states those.

## The precision is inferred within a trial

In Parr, Pezzulo and Friston 2022 the precision has a gamma prior with a
fixed rate (B.14) and is updated beside the states during inference (B.19,
B.20). It is a posterior expectation of the trial, like the policy
precision, which the reference restarts from its prior at every trial
(`spm_MDP_VB_X.m:433–434`). Nothing in that book or in Smith et al. 2022
makes one trial's posterior precision the next trial's prior (claude-11,
r33). So:

* the trial's turns are computed at the **prior precision**
  (`KindCounts.priorPrecision`, one over the prior rate);
* the **trial's precision** is the settled one, computed from the prior rate
  and that trial's own end-of-trial beliefs and observed outcomes
  (`KindCounts.IsTrialPrecision`);
* in the literature's form the next trial starts again from the prior rate,
  and nothing is carried. The War Machine carries it (next section).

**What that implies.** With the turns at the prior precision and nothing
carried, the trial's precision changes no belief, `F`, `G`, choice or count
in any trial. It is a quantity the trial reports, and `RunRecord` records
it. That is the price of not taking the joint fixed point of beliefs and
precision. Without carrying, inferring the precision has no effect on what
the machine does; with carrying (next section) it does.

## Carried between trials, one per kind (Joe, 2026-12-14)

Joe chose to carry the precision between trials, one per kind for now. That
has no source in the literature read (claude-11, r33, r37), and is stated
beside the within-trial form, which is the case of no carrying.

* `PrecisionSettings`: the first prior rate of each kind, the floor, the
  forgetting rate of the precision and the muted kinds, as settings.
* `PrecisionSettings.priorPrecision`: the precision a trial's turns are
  computed at: one over that trial's prior rate, per kind; 0 if muted.
* `PrecisionSettings.carriedRate`: **the next trial's prior rate** is the
  floored mixture of the rate this trial settled at
  (`Modal.precisionRateKind` at the settled precision, `exists_kindSettled`)
  and the first prior rate, weighted by the forgetting rate. A muted kind's
  rate is not carried (`carriedRate_muted`). It is at least the floor
  (`floor_le_carriedRate`).
* `priorPrecision_carried`: **with no forgetting, the next trial's prior
  precision is this trial's settled precision.** So with carrying the
  precision does change later trials: their likelihood is the one made
  precise at what the earlier trial inferred, and with it their beliefs, `F`
  and `G`.
* `KindCounts.IsTrialPrecisionKind`, `exists_isTrialPrecisionKind`,
  `nextRate`, `priorPrecision_nextRate`: **tied to a run.** On a run of the
  trial at the carried prior precision, the trial's precision per kind is 0
  on the muted kinds and settled with the floor on the others; it exists; the
  next prior rate is the carried rate of the rate at that precision; and with
  no forgetting the next trial's turns are computed at that precision.
* No carrying is the case where the next trial's prior rate is taken to be
  the same `rate₀` again; then "What that implies" above holds.

Declared for the carried form:

* **The shape stays at 1.** The book has `ζ = 1/β` only (B.15). A gamma
  posterior over several trials would have a shape that grows; that is not
  stated, and it has no source either. Carrying the rate alone makes all past
  trials count as one long trial. There is no conjugacy here: the likelihood
  is a tempered categorical.
* **With no forgetting, old trials weigh as much as new ones**, so once many
  trials have accumulated the precision responds less and less. The
  forgetting rate of the precision is the setting for that; it does for the
  rate what Smith et al. 2022, eq. 34, does for counts.
* **The cap.** A run of well-predicted outcomes drives the rate to the
  floor, and the precision to one over the floor.
* **A low precision recovers.** Near precision 0 the precise likelihood is
  flat; if the outcomes received are ones the likelihood itself gives more
  than average probability, the data term of the rate is negative, the rate
  falls and the precision rises. This is not proved here.

## What is stated

* `Modal.precisionRateOn`: the rate after a trial, summing for each kind
  only over the steps at which that kind received an outcome. A step with
  nothing received is left out: with the zero vector in its place the term
  would be `Σ_a Ã·ln A`, which is not zero, and the precision would move on a
  step with no observation. A "none due" level (`CascadeBuild`) is an outcome
  and counts. `precisionRateOn_all`: where every kind receives at every step
  it is `precisionRate`.
* `Modal.precisionRateOn_congr_at`, `precisionRateOn_eq_scalar`: at a kind
  and state the rate depends on the precision only through that entry.
* `Modal.flooredUpdate`: one over the larger of a floor and the rate.
  `Modal.FlooredSettled`: the precision is a fixed point of that at every
  kind and state.
* `Modal.exists_flooredSettled`: **with a positive floor on the rate a
  settled precision always exists**, positive and at most one over the floor.
  The floored update at one entry is a continuous map of an interval into
  itself (`exists_floored_fixed`, by the intermediate value theorem;
  `continuousOn_rateScalar`, `rateScalar_le`).
* `Modal.precisionSettled_of_flooredSettled`: where the rate is at least the
  floor everywhere and every kind receives at every step, a floored-settled
  precision is settled in the sense of `LikelihoodPrecision`.
* `Modal.FlooredSettledOff`, `exists_flooredSettledOff`: **muted kinds are
  a set given as a parameter.** Their precision is 0; the others' is settled
  with the floor; such a precision exists. `flooredSettledOff_none`: with no
  kind muted it is `FlooredSettled`.
* `KindCounts.priorPrecision`: one over the prior rate, and 0 for a muted
  kind, so the turns too have the muted kinds at 0.
* `KindCounts.precisionRateTrial`, `IsTrialPrecision`,
  `exists_isTrialPrecision`: for a run of the trial at the prior precision.
  The belief about each step is the run's end-of-trial state estimate and
  each kind's outcome vector is the outcome of that kind that was observed,
  as in per-kind learning.
* `KindCounts.learnTrialζ`: the counts learned from a run of a trial with a
  precision: the same definition as `learnTrial`. Learning is not made
  precise.
* **A precision per kind** (`Modal.precisionRateKind`, DQ14): where the
  precision of a kind does not depend on the state, its prior rate is one
  number per kind and its rate is that plus the sum over states of the
  per-state terms (the derivative with respect to the shared parameter;
  `precisionRateKind_eq`). `exists_kindSettled`: a floored-settled precision
  per kind exists.
* **A muted kind against the trial without it.** `KindCounts.addKind` is
  one more kind whose likelihood counts may vary with the state. With
  precision zero on the new kind (`muteNew`), the trial with it reads through
  the trial without it (`readsThrough_muted`), so the beliefs are the same
  (`beliefUnder_muted`) and `F` is larger by the logarithm of the number of
  the new kind's outcome levels at each step observed (`freeEnergy_muted`).
  Its novelty is still there: the novelty weight of the whole observation is
  that of the other kinds plus the new kind's, which reads the new kind's
  counts (`noveltyWhole_addKind`). Those vary with the state, so `G` and the
  choice can differ. No statement about `G` is made.

## Declared

* **The beliefs that enter are from a run made at the prior precision.** A
  joint fixed point of beliefs and precision, which is what updating both
  during inference would reach, is not stated.
* **Carrying the precision between trials has no source** in Parr 2022 or
  Smith 2022. It is Joe's choice of 2026-12-14 and is stated in the section
  on carrying above. A precision per kind and state, carried, is a possible
  later extension and is not stated.
* **No forgetting within a trial.** The book's update (B.14 to B.19) has no
  forgetting rate, and no source for one is known (claude-11, r28 Q5). The
  forgetting rate of the carried precision is ours.
* The gradient form (B.20) is not stated. The floor is a positive number
  given as a parameter; nothing here says what it should be.
* **A muted kind's precision is fixed at 0 and kept out of the update**
  (`FlooredSettledOff`, `priorPrecision`). Otherwise the settled value, one
  over a positive rate, would unmute it after one trial. Which kinds are
  muted is a parameter, not an outcome of inference.
* The constant in `freeEnergy_muted` counts the steps at which the muted
  kind received an outcome. A run of `trialζ` observes every kind at every
  step, so that is every step up to `t`; with a step at which the kind
  receives nothing the factor there would be 1.
* The War Machine's precision is one per kind (Joe, 2026-12-14).
-/

namespace DarkTower.AIF

open scoped BigOperators

/-- **A floored update of one number has a fixed point.** If `rate` is
continuous on the positive reals and bounded above there, then for a positive
floor some positive `z`, at most one over the floor, is one over the larger
of the floor and `rate z`. -/
theorem exists_floored_fixed {floor R : ℝ} (hfloor : 0 < floor) (rate : ℝ → ℝ)
    (hcont : ContinuousOn rate (Set.Ioi 0)) (hR : ∀ z, 0 < z → rate z ≤ R) :
    ∃ z, 0 < z ∧ z ≤ 1 / floor ∧ z = 1 / max floor (rate z) := by
  have hR' : 0 < max floor R := lt_of_lt_of_le hfloor (le_max_left _ _)
  have ha : 0 < 1 / max floor R := one_div_pos.mpr hR'
  have hab : 1 / max floor R ≤ 1 / floor := one_div_le_one_div_of_le hfloor (le_max_left _ _)
  have hsub : Set.Icc (1 / max floor R) (1 / floor) ⊆ Set.Ioi 0 :=
    fun z hz => lt_of_lt_of_le ha hz.1
  have hc : ContinuousOn (fun z => 1 / max floor (rate z) - z)
      (Set.Icc (1 / max floor R) (1 / floor)) := by
    refine ContinuousOn.sub ?_ continuousOn_id
    refine ContinuousOn.div continuousOn_const
      (ContinuousOn.sup continuousOn_const (hcont.mono hsub)) ?_
    intro z _
    exact (lt_of_lt_of_le hfloor (le_max_left _ _)).ne'
  have h0 : (0 : ℝ) ∈ Set.Icc
      ((fun z => 1 / max floor (rate z) - z) (1 / floor))
      ((fun z => 1 / max floor (rate z) - z) (1 / max floor R)) := by
    constructor
    · have : 1 / max floor (rate (1 / floor)) ≤ 1 / floor :=
        one_div_le_one_div_of_le hfloor (le_max_left _ _)
      show 1 / max floor (rate (1 / floor)) - 1 / floor ≤ 0
      linarith
    · have hm : max floor (rate (1 / max floor R)) ≤ max floor R :=
        max_le_max le_rfl (hR _ ha)
      have : 1 / max floor R ≤ 1 / max floor (rate (1 / max floor R)) :=
        one_div_le_one_div_of_le (lt_of_lt_of_le hfloor (le_max_left _ _)) hm
      show 0 ≤ 1 / max floor (rate (1 / max floor R)) - 1 / max floor R
      linarith
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hab hc h0
  refine ⟨z, lt_of_lt_of_le ha hz.1, hz.2, ?_⟩
  have : 1 / max floor (rate z) - z = 0 := hz0
  linarith

namespace Modal

variable {S : Type*} {M : Type*} {O : M → Type*} [∀ m, Fintype (O m)]
  (L : Modal S O) (ζ : M → S → ℝ)

/-- **The rate of the precision after a trial, over the steps at which each
kind received an outcome.** `rcv τ m` says whether kind `m` received one at
step `τ`. -/
noncomputable def precisionRateOn (rcv : ℕ → M → Bool) (rate₀ : M → S → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) (s : S) : ℝ :=
  rate₀ m s + ∑ τ ∈ Finset.range (T + 1),
    if rcv τ m then X τ s * ∑ a, ((L.temper ζ).A m s a - ℓ τ m a) * Real.log (L.A m s a)
    else 0

/-- Where every kind receives an outcome at every step it is
`precisionRate`. -/
theorem precisionRateOn_all (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ)
    (X : ℕ → S → ℝ) (m : M) (s : S) :
    L.precisionRateOn ζ (fun _ _ => true) rate₀ T ℓ X m s =
      L.precisionRate ζ rate₀ T ℓ X m s := by
  unfold precisionRateOn precisionRate
  simp

/-- The rate at one kind and state, as a function of the precision there. -/
noncomputable def rateScalar (rcv : ℕ → M → Bool) (rate₀ : M → S → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) (s : S) (z : ℝ) : ℝ :=
  rate₀ m s + ∑ τ ∈ Finset.range (T + 1),
    if rcv τ m then
      X τ s * ∑ a, (L.A m s a ^ z / ∑ b, L.A m s b ^ z - ℓ τ m a) * Real.log (L.A m s a)
    else 0

/-- **At a kind and state the rate depends on the precision only through
that entry.** -/
theorem precisionRateOn_eq_scalar (rcv : ℕ → M → Bool) (rate₀ : M → S → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) (s : S) :
    L.precisionRateOn ζ rcv rate₀ T ℓ X m s = L.rateScalar rcv rate₀ T ℓ X m s (ζ m s) := rfl

theorem precisionRateOn_congr_at {ζ ζ' : M → S → ℝ} (rcv : ℕ → M → Bool)
    (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) (s : S)
    (h : ζ m s = ζ' m s) :
    L.precisionRateOn ζ rcv rate₀ T ℓ X m s = L.precisionRateOn ζ' rcv rate₀ T ℓ X m s := by
  rw [precisionRateOn_eq_scalar, precisionRateOn_eq_scalar, h]

theorem sum_rpow_pos (m : M) (s : S) (z : ℝ) : 0 < ∑ b, L.A m s b ^ z :=
  L.partition_pos (fun _ _ => z) m s

theorem rpow_div_nonneg (m : M) (s : S) (z : ℝ) (a : O m) :
    0 ≤ L.A m s a ^ z / ∑ b, L.A m s b ^ z :=
  (L.temper (fun _ _ => z)).A_nonneg m s a

theorem rpow_div_le_one (m : M) (s : S) (z : ℝ) (a : O m) :
    L.A m s a ^ z / ∑ b, L.A m s b ^ z ≤ 1 := by
  have hsum := (L.temper (fun _ _ => z)).A_sum m s
  have hle := Finset.single_le_sum (f := fun a => (L.temper (fun _ _ => z)).A m s a)
    (fun a _ => (L.temper (fun _ _ => z)).A_nonneg m s a) (Finset.mem_univ a)
  rw [hsum] at hle
  exact hle

/-- The rate at an entry is continuous in the precision there, for positive
precision. -/
theorem continuousOn_rateScalar (rcv : ℕ → M → Bool) (rate₀ : M → S → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) (s : S) :
    ContinuousOn (L.rateScalar rcv rate₀ T ℓ X m s) (Set.Ioi 0) := by
  have hpow : ∀ a : O m, ContinuousOn (fun z : ℝ => L.A m s a ^ z) (Set.Ioi 0) :=
    fun a z hz => (Real.continuousAt_const_rpow' (ne_of_gt hz)).continuousWithinAt
  have hden : ContinuousOn (fun z : ℝ => ∑ b, L.A m s b ^ z) (Set.Ioi 0) :=
    continuousOn_finsetSum _ fun b _ => hpow b
  have hfrac : ∀ a : O m,
      ContinuousOn (fun z : ℝ => L.A m s a ^ z / ∑ b, L.A m s b ^ z) (Set.Ioi 0) :=
    fun a => (hpow a).div hden fun z _ => (L.sum_rpow_pos m s z).ne'
  unfold rateScalar
  refine continuousOn_const.add (continuousOn_finsetSum _ fun τ _ => ?_)
  by_cases hr : rcv τ m = true
  · simp only [hr, if_true]
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun a _ =>
      ((hfrac a).sub continuousOn_const).mul continuousOn_const)
  · simp only [hr, Bool.false_eq_true, if_false]
    exact continuousOn_const

/-- A bound on the rate at an entry that does not mention the precision. -/
noncomputable def rateBound (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ)
    (X : ℕ → S → ℝ) (m : M) (s : S) : ℝ :=
  |rate₀ m s| + ∑ τ ∈ Finset.range (T + 1),
    |X τ s| * ∑ a, (1 + |ℓ τ m a|) * |Real.log (L.A m s a)|

theorem rateScalar_le (rcv : ℕ → M → Bool) (rate₀ : M → S → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) (s : S) (z : ℝ) :
    L.rateScalar rcv rate₀ T ℓ X m s z ≤ L.rateBound rate₀ T ℓ X m s := by
  unfold rateScalar rateBound
  refine add_le_add (le_abs_self _) (Finset.sum_le_sum fun τ _ => ?_)
  have hnn : 0 ≤ |X τ s| * ∑ a, (1 + |ℓ τ m a|) * |Real.log (L.A m s a)| :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun a _ =>
      mul_nonneg (by positivity) (abs_nonneg _))
  split_ifs
  · have hin : |∑ a, (L.A m s a ^ z / ∑ b, L.A m s b ^ z - ℓ τ m a) * Real.log (L.A m s a)| ≤
        ∑ a, (1 + |ℓ τ m a|) * |Real.log (L.A m s a)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h1 := L.rpow_div_nonneg m s z a
      have h2 := L.rpow_div_le_one m s z a
      calc |L.A m s a ^ z / ∑ b, L.A m s b ^ z - ℓ τ m a|
          ≤ |L.A m s a ^ z / ∑ b, L.A m s b ^ z| + |ℓ τ m a| := abs_sub _ _
        _ ≤ 1 + |ℓ τ m a| := by rw [abs_of_nonneg h1]; linarith
    calc X τ s * ∑ a, (L.A m s a ^ z / ∑ b, L.A m s b ^ z - ℓ τ m a) * Real.log (L.A m s a)
        ≤ |X τ s * ∑ a, (L.A m s a ^ z / ∑ b, L.A m s b ^ z - ℓ τ m a) *
            Real.log (L.A m s a)| := le_abs_self _
      _ = |X τ s| * |∑ a, (L.A m s a ^ z / ∑ b, L.A m s b ^ z - ℓ τ m a) *
            Real.log (L.A m s a)| := abs_mul _ _
      _ ≤ |X τ s| * ∑ a, (1 + |ℓ τ m a|) * |Real.log (L.A m s a)| :=
          mul_le_mul_of_nonneg_left hin (abs_nonneg _)
  · exact hnn

/-- One over the larger of the floor and the rate. -/
noncomputable def flooredUpdate (floor : ℝ) (rcv : ℕ → M → Bool) (rate₀ : M → S → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) (s : S) : ℝ :=
  1 / max floor (L.precisionRateOn ζ rcv rate₀ T ℓ X m s)

theorem flooredUpdate_pos {floor : ℝ} (hfloor : 0 < floor) (rcv : ℕ → M → Bool)
    (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) (s : S) :
    0 < L.flooredUpdate ζ floor rcv rate₀ T ℓ X m s :=
  one_div_pos.mpr (lt_of_lt_of_le hfloor (le_max_left _ _))

theorem flooredUpdate_le {floor : ℝ} (hfloor : 0 < floor) (rcv : ℕ → M → Bool)
    (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) (s : S) :
    L.flooredUpdate ζ floor rcv rate₀ T ℓ X m s ≤ 1 / floor :=
  one_div_le_one_div_of_le hfloor (le_max_left _ _)

/-- **The precision is settled, with a floor on the rate**: at every kind and
state it is one over the larger of the floor and the rate computed at it. -/
def FlooredSettled (floor : ℝ) (rcv : ℕ → M → Bool) (rate₀ : M → S → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) : Prop :=
  ∀ m s, ζ m s = L.flooredUpdate ζ floor rcv rate₀ T ℓ X m s

/-- **With a positive floor on the rate, a settled precision exists.** -/
theorem exists_flooredSettled {floor : ℝ} (hfloor : 0 < floor) (rcv : ℕ → M → Bool)
    (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) :
    ∃ ζ : M → S → ℝ, (∀ m s, 0 < ζ m s ∧ ζ m s ≤ 1 / floor) ∧
      L.FlooredSettled ζ floor rcv rate₀ T ℓ X := by
  have hex : ∀ m s, ∃ z, 0 < z ∧ z ≤ 1 / floor ∧
      z = 1 / max floor (L.rateScalar rcv rate₀ T ℓ X m s z) := fun m s =>
    exists_floored_fixed hfloor _ (L.continuousOn_rateScalar rcv rate₀ T ℓ X m s)
      (fun z _ => L.rateScalar_le rcv rate₀ T ℓ X m s z)
  choose ζ h1 h2 h3 using hex
  exact ⟨ζ, fun m s => ⟨h1 m s, h2 m s⟩, fun m s => h3 m s⟩

/-- Where the rate is at least the floor everywhere and every kind receives
at every step, a floored-settled precision is settled. -/
theorem precisionSettled_of_flooredSettled {floor : ℝ} (hfloor : 0 < floor)
    (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ)
    (hfix : L.FlooredSettled ζ floor (fun _ _ => true) rate₀ T ℓ X)
    (habove : ∀ m s, floor ≤ L.precisionRate ζ rate₀ T ℓ X m s) :
    L.PrecisionSettled ζ rate₀ T ℓ X := by
  intro m s
  refine ⟨lt_of_lt_of_le hfloor (habove m s), ?_⟩
  have h := hfix m s
  unfold flooredUpdate at h
  rw [L.precisionRateOn_all, max_eq_right (habove m s)] at h
  exact h

/-- **Settled off a set of muted kinds**: a muted kind's precision is 0; every
other kind's is settled with the floor. -/
def FlooredSettledOff (muted : M → Bool) (floor : ℝ) (rcv : ℕ → M → Bool) (rate₀ : M → S → ℝ)
    (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) : Prop :=
  ∀ m s, (muted m = true → ζ m s = 0) ∧
    (muted m = false → ζ m s = L.flooredUpdate ζ floor rcv rate₀ T ℓ X m s)

/-- With no kind muted it is `FlooredSettled`. -/
theorem flooredSettledOff_none (floor : ℝ) (rcv : ℕ → M → Bool) (rate₀ : M → S → ℝ)
    (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) :
    L.FlooredSettledOff ζ (fun _ => false) floor rcv rate₀ T ℓ X ↔
      L.FlooredSettled ζ floor rcv rate₀ T ℓ X :=
  ⟨fun h m s => (h m s).2 rfl, fun h m s => ⟨fun hm => absurd hm (by simp), fun _ => h m s⟩⟩

/-- **A precision settled off the muted kinds exists**: 0 on the muted kinds,
positive and at most one over the floor on the others. -/
theorem exists_flooredSettledOff (muted : M → Bool) {floor : ℝ} (hfloor : 0 < floor)
    (rcv : ℕ → M → Bool) (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ)
    (X : ℕ → S → ℝ) :
    ∃ ζ : M → S → ℝ, (∀ m s, muted m = false → 0 < ζ m s ∧ ζ m s ≤ 1 / floor) ∧
      L.FlooredSettledOff ζ muted floor rcv rate₀ T ℓ X := by
  obtain ⟨ζ, hpos, hset⟩ := L.exists_flooredSettled hfloor rcv rate₀ T ℓ X
  refine ⟨fun m s => if muted m = true then 0 else ζ m s, ?_, ?_⟩
  · intro m s hm
    simp only [hm, Bool.false_eq_true, if_false]
    exact hpos m s
  · intro m s
    refine ⟨fun hm => by simp [hm], fun hm => ?_⟩
    have hz : (fun m s => if muted m = true then 0 else ζ m s) m s = ζ m s := by simp [hm]
    unfold flooredUpdate
    rw [L.precisionRateOn_congr_at rcv rate₀ T ℓ X m s hz, hz]
    exact hset m s

/-! ### A precision per kind -/

variable [Fintype S]

/-- **The rate of a precision that is one number per kind**: the prior rate
of the kind plus the sum over states of the per-state terms. This is the
derivative with respect to the shared parameter (claude-11, r33). -/
noncomputable def precisionRateKind (rcv : ℕ → M → Bool) (rate₀ : M → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) : ℝ :=
  rate₀ m + ∑ s, L.precisionRateOn ζ rcv (fun _ _ => 0) T ℓ X m s

/-- The same, for a precision `z` per kind given as a number. -/
noncomputable def rateKindScalar (rcv : ℕ → M → Bool) (rate₀ : M → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) (z : ℝ) : ℝ :=
  rate₀ m + ∑ s, L.rateScalar rcv (fun _ _ => 0) T ℓ X m s z

theorem precisionRateKind_eq (z : M → ℝ) (rcv : ℕ → M → Bool) (rate₀ : M → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) :
    L.precisionRateKind (fun m _ => z m) rcv rate₀ T ℓ X m =
      L.rateKindScalar rcv rate₀ T ℓ X m (z m) := rfl

/-- **A floored-settled precision per kind exists.** -/
theorem exists_kindSettled {floor : ℝ} (hfloor : 0 < floor) (rcv : ℕ → M → Bool)
    (rate₀ : M → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) :
    ∃ z : M → ℝ, (∀ m, 0 < z m ∧ z m ≤ 1 / floor) ∧
      ∀ m, z m = 1 / max floor (L.precisionRateKind (fun m _ => z m) rcv rate₀ T ℓ X m) := by
  have hex : ∀ m, ∃ z, 0 < z ∧ z ≤ 1 / floor ∧
      z = 1 / max floor (L.rateKindScalar rcv rate₀ T ℓ X m z) := fun m => by
    refine exists_floored_fixed (R := rate₀ m + ∑ s, L.rateBound (fun _ _ => 0) T ℓ X m s)
      hfloor _ ?_ ?_
    · unfold rateKindScalar
      exact continuousOn_const.add (continuousOn_finsetSum _ fun s _ =>
        L.continuousOn_rateScalar rcv (fun _ _ => 0) T ℓ X m s)
    · intro z _
      unfold rateKindScalar
      exact add_le_add le_rfl (Finset.sum_le_sum fun s _ =>
        L.rateScalar_le rcv (fun _ _ => 0) T ℓ X m s z)
  choose z h1 h2 h3 using hex
  exact ⟨z, fun m => ⟨h1 m, h2 m⟩, fun m => by rw [L.precisionRateKind_eq]; exact h3 m⟩

end Modal

/-! ## Carrying the precision between trials, one per kind

Joe, 2026-12-14: "Let's go with carried 'one per kind' for now, we could
extend to 'one per kind and state' later". -/

/-- The settings for a carried precision per kind: the first prior rate of
each kind, the floor on the rate, the forgetting rate of the precision, and
the muted kinds. None is a constant of the specification. -/
structure PrecisionSettings (M : Type*) where
  rate₁ : M → ℝ
  rate₁_pos : ∀ m, 0 < rate₁ m
  floor : ℝ
  floor_pos : 0 < floor
  /-- The forgetting rate of the precision, in `(0, 1]`: 1 carries the rate
  as it is; below 1 pulls it back towards the first prior rate. -/
  omega : ℝ
  omega_pos : 0 < omega
  omega_le : omega ≤ 1
  muted : M → Bool

namespace PrecisionSettings

variable {M : Type*} (σ : PrecisionSettings M)

/-- **The prior rate of the next trial**, from the prior rate `rate₀` this
trial started with and the rate `rate` it settled at: the floored mixture of
the settled rate and the first prior rate. A muted kind's rate is not
carried. -/
noncomputable def carriedRate (rate₀ rate : M → ℝ) (m : M) : ℝ :=
  if σ.muted m = true then rate₀ m
  else max σ.floor (σ.omega * rate m + (1 - σ.omega) * σ.rate₁ m)

/-- The prior precision a trial's turns are computed at, one per kind: one
over the prior rate, and 0 for a muted kind. -/
noncomputable def priorPrecision {S : Type*} (rate₀ : M → ℝ) : M → S → ℝ :=
  fun m _ => if σ.muted m = true then 0 else 1 / rate₀ m

theorem carriedRate_muted (rate₀ rate : M → ℝ) {m : M} (hm : σ.muted m = true) :
    σ.carriedRate rate₀ rate m = rate₀ m := by
  simp [carriedRate, hm]

theorem floor_le_carriedRate (rate₀ rate : M → ℝ) {m : M} (hm : σ.muted m = false) :
    σ.floor ≤ σ.carriedRate rate₀ rate m := by
  simp only [carriedRate, hm, Bool.false_eq_true, if_false]
  exact le_max_left _ _

theorem carriedRate_pos (rate₀ rate : M → ℝ) {m : M} (hm : σ.muted m = false) :
    0 < σ.carriedRate rate₀ rate m :=
  lt_of_lt_of_le σ.floor_pos (σ.floor_le_carriedRate rate₀ rate hm)

/-- With no forgetting the settled rate itself is carried, floored. -/
theorem carriedRate_of_omega_one (h1 : σ.omega = 1) (rate₀ rate : M → ℝ) {m : M}
    (hm : σ.muted m = false) : σ.carriedRate rate₀ rate m = max σ.floor (rate m) := by
  simp [carriedRate, hm, h1]

/-- **With no forgetting, the next trial's prior precision is this trial's
settled precision**: what one trial infers is what the next starts from. -/
theorem priorPrecision_carried {S : Type*} (h1 : σ.omega = 1) (rate₀ rate : M → ℝ)
    (z : M → ℝ) {m : M} (hm : σ.muted m = false) (hz : z m = 1 / max σ.floor (rate m))
    (s : S) : σ.priorPrecision (σ.carriedRate rate₀ rate) m s = z m := by
  simp only [priorPrecision, hm, Bool.false_eq_true, if_false]
  rw [σ.carriedRate_of_omega_one h1 rate₀ rate hm, hz]

/-- A muted kind stays muted in the next trial's turns. -/
theorem priorPrecision_muted {S : Type*} (rate₀ : M → ℝ) {m : M} (hm : σ.muted m = true)
    (s : S) : σ.priorPrecision rate₀ m s = 0 := by
  simp [priorPrecision, hm]

/-- With forgetting, the carried rate lies between the floored settled rate
and the first prior rate: it is their mixture, floored. -/
theorem carriedRate_le (rate₀ rate : M → ℝ) {m : M} (hm : σ.muted m = false) :
    σ.carriedRate rate₀ rate m ≤ max σ.floor (max (rate m) (σ.rate₁ m)) := by
  simp only [carriedRate, hm, Bool.false_eq_true, if_false]
  refine max_le_max le_rfl ?_
  have h1 : rate m ≤ max (rate m) (σ.rate₁ m) := le_max_left _ _
  have h2 : σ.rate₁ m ≤ max (rate m) (σ.rate₁ m) := le_max_right _ _
  have hω := σ.omega_pos.le
  have hω' : 0 ≤ 1 - σ.omega := by linarith [σ.omega_le]
  nlinarith [mul_le_mul_of_nonneg_left h1 hω, mul_le_mul_of_nonneg_left h2 hω']

end PrecisionSettings

namespace KindCounts

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision
open Modalities

section Run

variable {S : Type*} {M : Type*} {O : M → Type*} [∀ m, Fintype (O m)]
  [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [∀ m, DecidableEq (O m)]
  [∀ m, Nonempty (O m)] {U : Type*} {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] {T : ℕ}
  (k : KindCounts S O) (ζ : M → S → ℝ) (F : ForwardModel S O₀ U)
  (E : Habit (Policy U T)) (β : PolicyTemperature) (hT : 0 < T)
  [Fintype U] [DecidableEq U]

/-- The prior precision: one over the prior rate; 0 for a muted kind. -/
noncomputable def priorPrecision (muted : M → Bool) (rate₀ : M → S → ℝ) : M → S → ℝ :=
  fun m s => if muted m = true then 0 else 1 / rate₀ m s

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [∀ m, DecidableEq (O m)]
  [∀ m, Nonempty (O m)] [∀ m, Fintype (O m)] in
theorem priorPrecision_muted {muted : M → Bool} (rate₀ : M → S → ℝ) {m : M}
    (hm : muted m = true) (s : S) : priorPrecision muted rate₀ m s = 0 := by
  simp [priorPrecision, hm]

/-- **The rate of the precision after a run.** The belief about each step is
the run's end-of-trial state estimate; each kind's outcome vector is the
outcome of that kind that was observed. A run of a trial observes every kind
at every step. -/
noncomputable def precisionRateTrial (ζ' : M → S → ℝ) (rate₀ : M → S → ℝ)
    (r : TrialRun (k.trialζ ζ F E β hT)) (m : M) (s : S) : ℝ :=
  k.likelihood.precisionRateOn ζ' (fun _ _ => true) rate₀ T
    (fun τ m a => if r.obs τ m = a then 1 else 0) r.stateEstimate m s

/-- **`ζ'` is the trial's precision**: the trial was run at the prior
precision, with the muted kinds at 0, and `ζ'` is 0 on the muted kinds and
settled, with a floor on the rate, on the others, on that run's end-of-trial
beliefs and observed outcomes. -/
def IsTrialPrecision (muted : M → Bool) (floor : ℝ) (rate₀ : M → S → ℝ)
    (r : TrialRun (k.trialζ (priorPrecision muted rate₀) F E β hT)) (ζ' : M → S → ℝ) : Prop :=
  k.likelihood.FlooredSettledOff ζ' muted floor (fun _ _ => true) rate₀ T
    (fun τ m a => if r.obs τ m = a then 1 else 0) r.stateEstimate

/-- **Every run has a precision**: 0 on the muted kinds, positive and at most
one over the floor on the others. -/
theorem exists_isTrialPrecision (muted : M → Bool) {floor : ℝ} (hfloor : 0 < floor)
    (rate₀ : M → S → ℝ) (r : TrialRun (k.trialζ (priorPrecision muted rate₀) F E β hT)) :
    ∃ ζ' : M → S → ℝ, (∀ m s, muted m = false → 0 < ζ' m s ∧ ζ' m s ≤ 1 / floor) ∧
      k.IsTrialPrecision F E β hT muted floor rate₀ r ζ' :=
  k.likelihood.exists_flooredSettledOff muted hfloor _ rate₀ T _ _

/-- **Learning the counts from a run of the trial with a precision**: as
`learnTrial`. -/
noncomputable def learnTrialζ (η : ℝ) (hη : 0 ≤ η) (r : TrialRun (k.trialζ ζ F E β hT)) :
    KindCounts S O :=
  k.learn T η hη (fun τ m a => if r.obs τ m = a then 1 else 0)
    (fun τ m a => by split_ifs <;> norm_num)
    r.stateEstimate r.stateEstimate_nonneg

/-! ### The carried precision, on a run -/

/-- **`z` is the trial's precision per kind**: the trial was run at the
carried prior precision; `z` is 0 on the muted kinds and, on the others,
settled with the floor on that run's end-of-trial beliefs and observed
outcomes, from the prior rate `rate₀` the trial started with. -/
def IsTrialPrecisionKind (σ : PrecisionSettings M) (rate₀ : M → ℝ)
    (r : TrialRun (k.trialζ (σ.priorPrecision rate₀) F E β hT)) (z : M → ℝ) : Prop :=
  ∀ m, (σ.muted m = true → z m = 0) ∧
    (σ.muted m = false → z m = 1 / max σ.floor
      (k.likelihood.precisionRateKind (fun m _ => z m) (fun _ _ => true) rate₀ T
        (fun τ m a => if r.obs τ m = a then 1 else 0) r.stateEstimate m))

/-- **Every run has a precision per kind.** -/
theorem exists_isTrialPrecisionKind (σ : PrecisionSettings M) (rate₀ : M → ℝ)
    (r : TrialRun (k.trialζ (σ.priorPrecision rate₀) F E β hT)) :
    ∃ z : M → ℝ, (∀ m, σ.muted m = false → 0 < z m ∧ z m ≤ 1 / σ.floor) ∧
      k.IsTrialPrecisionKind F E β hT σ rate₀ r z := by
  obtain ⟨z, hpos, hset⟩ := k.likelihood.exists_kindSettled σ.floor_pos (fun _ _ => true) rate₀ T
    (fun τ m a => if r.obs τ m = a then 1 else 0) r.stateEstimate
  refine ⟨fun m => if σ.muted m = true then 0 else z m, ?_, ?_⟩
  · intro m hm
    simp only [hm, Bool.false_eq_true, if_false]
    exact hpos m
  · intro m
    refine ⟨fun hm => by simp [hm], fun hm => ?_⟩
    rw [k.likelihood.precisionRateKind_eq (fun m => if σ.muted m = true then 0 else z m)]
    simp only [hm, Bool.false_eq_true, if_false]
    rw [← k.likelihood.precisionRateKind_eq z]
    exact hset m

/-- **The prior rate of the next trial**: the carried rate of the rate this
run settled at. -/
noncomputable def nextRate (σ : PrecisionSettings M) (rate₀ : M → ℝ)
    (r : TrialRun (k.trialζ (σ.priorPrecision rate₀) F E β hT)) (z : M → ℝ) : M → ℝ :=
  σ.carriedRate rate₀ fun m =>
    k.likelihood.precisionRateKind (fun m _ => z m) (fun _ _ => true) rate₀ T
      (fun τ m a => if r.obs τ m = a then 1 else 0) r.stateEstimate m

/-- **With no forgetting, the next trial's turns are computed at the
precision this run inferred.** -/
theorem priorPrecision_nextRate (σ : PrecisionSettings M) (h1 : σ.omega = 1) (rate₀ : M → ℝ)
    (r : TrialRun (k.trialζ (σ.priorPrecision rate₀) F E β hT)) (z : M → ℝ)
    (hz : k.IsTrialPrecisionKind F E β hT σ rate₀ r z) {m : M} (hm : σ.muted m = false)
    (s : S) :
    σ.priorPrecision (k.nextRate F E β hT σ rate₀ r z) m s = z m :=
  σ.priorPrecision_carried h1 rate₀ _ z hm ((hz m).2 hm) s

end Run

/-! ## A muted kind -/

section Muted

universe u

variable {M : Type*} {O : M → Type u} {On : Type u}
  {S : Type*} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  [∀ m, Fintype (O m)] [Fintype On]

variable (k : KindCounts S O) (an : S → On → ℝ) (cn : On → ℝ) (han : ∀ s o, 0 < an s o)
  (hcn : ∀ o, 0 < cn o)

/-- **Counts with one more kind**, whose likelihood counts may depend on the
state. `addFlat` is the case where they do not. -/
def addKind : KindCounts S (AddKind O On) where
  a := fun m' => match m' with
    | none => fun s (o : On) => an s o
    | some m => k.a m
  a_pos := fun m' => match m' with
    | none => fun s (o : On) => han s o
    | some m => k.a_pos m
  c := fun m' => match m' with
    | none => fun (o : On) => cn o
    | some m => k.c m
  c_pos := fun m' => match m' with
    | none => fun (o : On) => hcn o
    | some m => k.c_pos m

/-- Precision zero on the new kind and `ζ` on the others. -/
def muteNew (ζ : M → S → ℝ) : Option M → S → ℝ
  | none => fun _ => 0
  | some m => ζ m

variable [∀ m, Nonempty (O m)] [Nonempty On]

/-- With the new kind muted, the likelihood of a whole observation is one
over the number of the new kind's outcome levels times the likelihood of the
rest. The factor does not depend on the state. -/
theorem muted_joint (ζ : M → S → ℝ) (s : S) (o' : ∀ m', AddKind O On m') :
    ((k.addKind an cn han hcn).likelihood.temper (muteNew ζ)).joint s o' =
      (1 / (Fintype.card On : ℝ)) * (k.likelihood.temper ζ).joint s (restrict o') := by
  unfold Modal.joint prodMass
  rw [Fintype.prod_option]
  congr 1
  exact (k.addKind an cn han hcn).likelihood.temper_zero (muteNew ζ) none s (o' none) rfl

/-- **The novelty weight with the new kind** is that of the other kinds plus
the new kind's own, which reads the new kind's counts. Muting does not
remove it. -/
theorem noveltyWhole_addKind (o' : ∀ m', AddKind O On m') (s : S) :
    (k.addKind an cn han hcn).noveltyWhole o' s =
      (k.addKind an cn han hcn).novelty none (o' none) s + k.noveltyWhole (restrict o') s := by
  unfold noveltyWhole
  rw [Fintype.sum_option]
  rfl

variable [∀ m, DecidableEq (O m)] [DecidableEq On]
  {U : Type*} {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] {T : ℕ}
  (ζ : M → S → ℝ) (F : ForwardModel S O₀ U) (E : Habit (Policy U T)) (β : PolicyTemperature)
  (hT : 0 < T)

/-- **The trial with a muted kind reads through the trial without it.** -/
theorem readsThrough_muted :
    ReadsThrough (k.trialζ ζ F E β hT)
      ((k.addKind an cn han hcn).trialζ (muteNew ζ) F E β hT)
      restrict (fun _ => 1 / (Fintype.card On : ℝ)) where
  A := fun s o' => k.muted_joint an cn han hcn ζ s o'
  κ_pos := fun _ => one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  B := rfl
  q₀ := rfl
  E := rfl
  beta := rfl

/-- **The beliefs are the same** with the muted kind as without it. -/
theorem beliefUnder_muted (o' : ℕ → ∀ m', AddKind O On m') (π : Policy U T) (t : ℕ) :
    ((k.addKind an cn han hcn).trialζ (muteNew ζ) F E β hT).beliefUnder o' π t =
      (k.trialζ ζ F E β hT).beliefUnder (fun τ => restrict (o' τ)) π t :=
  (k.readsThrough_muted an cn han hcn ζ F E β hT).beliefUnder_eq o' π t

/-- **`F` differs by a constant that mentions neither the policy nor what
was observed**: the logarithm of the number of the muted kind's outcome
levels, once for each step observed. -/
theorem freeEnergy_muted (o' : ℕ → ∀ m', AddKind O On m') (π : Policy U T) (t : ℕ) :
    ((k.addKind an cn han hcn).trialζ (muteNew ζ) F E β hT).freeEnergy o' π t =
      (k.trialζ ζ F E β hT).freeEnergy (fun τ => restrict (o' τ)) π t +
        ↑(∑ _τ ∈ Finset.range (t + 1), -Real.log (1 / (Fintype.card On : ℝ))) :=
  (k.readsThrough_muted an cn han hcn ζ F E β hT).freeEnergy_eq o' π t

end Muted

end KindCounts

end DarkTower.AIF
