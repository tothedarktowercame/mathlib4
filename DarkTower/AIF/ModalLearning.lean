import DarkTower.AIF.Modalities
import DarkTower.AIF.TrialLearning

/-!
# Learning with several kinds of outcome

`TrialLearning` keeps one table of counts for the likelihood and one for the
preferences, for one outcome type. With several kinds of outcome
(`Modalities`) the papers and the reference keep **one table per kind**
(Friston et al. 2017, "Deep temporal models", Table 2: `a^(i,m)`; the
reference's `a{g}`, `spm_MDP_VB_X.m:1112–1124`). This module states that
(diagram queue DQ1, criteria 5 and 6, `futon2 wm-defproject.clj`).

* `KindCounts`: for each kind `m`, counts `a m s o` for its likelihood and
  `c m o` for its preference, all positive. The prior counts are the counts
  a trial starts with.
* `KindCounts.likelihood`, `KindCounts.preference`: each table divided by
  its totals. The preference for a whole observation is the product of the
  per-kind preferences (`Modalities.prodMass`).
* `KindCounts.learn`: at the end of a trial each step `τ` adds, to kind `m`,
  the learning rate times (that kind's outcome vector at `τ`) ⊗ (the state
  estimate about `τ`); and to the preference counts of kind `m`, the rate
  times that kind's outcome vector. Joe ruled on 2026-12-13 that C is
  learned.
* `KindCounts.novelty`: the weight `½(a⁻¹ − a₀⁻¹)` per kind, and
  `novelty_whole`: the expected novelty of a whole observation is the **sum**
  of the per-kind novelties. Unlike risk (`Modal.risk_split`) there is no
  extra term.

## Declared

* **Per-kind counts are a different prior from one table over whole
  observations.** A product of Dirichlet distributions, one per kind, is not
  a Dirichlet distribution on the product of the outcome sets. So learning
  per kind is not learning a joint table and then reading off the kinds, and
  nothing here says a joint table factorises (it need not). The per-kind
  form is the papers' and is what `novelty_whole` relies on: with independent
  priors per kind, the divergence of the product is the sum of the
  divergences.
* **The state estimate `X` is a parameter here.** It is meant to be the
  smoothed estimate weighted by the final posterior
  (`Trial.softStateEstimate`), not the filtered belief. It is not yet tied to
  a `Trial` over whole observations.
* **Totals grow by the mass of the estimate.** `learn_a_total` says the total
  of kind `m`'s counts in state `s` grows by `η·Σ_τ X τ s`. Over all states
  that is `η` per step only where the estimate sums to one; at an upper level
  what is passed up need not (`DeepTrial`).
* **Outcome vectors may be soft.** At an upper level kind `m`'s outcome
  vector is the kind-`m` marginal of what the level below passed up.
* **Adding a kind** (Joe, 2026-12-13: "kinds themselves could be extensible
  later too"). `learn_a_congr` says a kind's counts depend only on its own
  outcomes **at the same state estimate**. A new kind's observations change
  the beliefs, and so the estimate, and through it every kind's counts. What
  leaves the rest as it was is a kind whose likelihood does not depend on the
  state; that statement (conservativity) is not proved here (DQ1).
* Transition counts, first-state counts and the habit are as in
  `TrialLearning` and are not restated. In `KindCounts.trial` the
  transitions and the first-state belief are those of a given forward model
  `F` and the habit is given; **none of the three is learned in that
  trial**, and nothing here combines per-kind learning with
  `Concentrations.learnSoft`. `F`'s own likelihood and outcome type are not
  used.
-/

namespace DarkTower.AIF

open scoped BigOperators
open Modalities

variable {S : Type*} [Fintype S] [DecidableEq S]
variable {M : Type*} [Fintype M] [DecidableEq M] {O : M → Type*} [∀ m, Fintype (O m)]

/-- Counts per kind of outcome: `a m s o` for the likelihood of kind `m`,
`c m o` for its preference. -/
structure KindCounts (S : Type*) {M : Type*} (O : M → Type*) where
  a : ∀ m, S → O m → ℝ
  a_pos : ∀ m s o, 0 < a m s o
  c : ∀ m, O m → ℝ
  c_pos : ∀ m o, 0 < c m o

namespace KindCounts

variable (k : KindCounts S O)

/-- The total of kind `m`'s likelihood counts in state `s` (`a₀`). -/
def aTotal (m : M) (s : S) : ℝ := ∑ o, k.a m s o

/-- The total of kind `m`'s preference counts. -/
def cTotal (m : M) : ℝ := ∑ o, k.c m o

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] in
theorem aTotal_pos [∀ m, Nonempty (O m)] (m : M) (s : S) : 0 < k.aTotal m s :=
  Finset.sum_pos (fun o _ => k.a_pos m s o) Finset.univ_nonempty

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] in
theorem cTotal_pos [∀ m, Nonempty (O m)] (m : M) : 0 < k.cTotal m :=
  Finset.sum_pos (fun o _ => k.c_pos m o) Finset.univ_nonempty

/-- The likelihood read from the counts: one table per kind, each count
divided by its total. -/
noncomputable def likelihood [∀ m, Nonempty (O m)] : Modal S O where
  A := fun m s o => k.a m s o / k.aTotal m s
  A_nonneg := fun m s o => div_nonneg (k.a_pos m s o).le (k.aTotal_pos m s).le
  A_sum := fun m s => by
    rw [← Finset.sum_div]
    exact div_self (k.aTotal_pos m s).ne'

/-- The preference of kind `m` read from its counts. -/
noncomputable def preference (m : M) (o : O m) : ℝ := k.c m o / k.cTotal m

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] in
/-- A preference read from counts is positive, so risk against it is finite. -/
theorem preference_pos [∀ m, Nonempty (O m)] (m : M) (o : O m) : 0 < k.preference m o :=
  div_pos (k.c_pos m o) (k.cTotal_pos m)

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] in
theorem preference_sum [∀ m, Nonempty (O m)] (m : M) : ∑ o, k.preference m o = 1 := by
  unfold preference
  rw [← Finset.sum_div]
  exact div_self (k.cTotal_pos m).ne'

omit [Fintype S] [DecidableEq S] in
/-- The preference for a whole observation, the product over kinds, is a
distribution. -/
theorem preference_whole_sum [∀ m, Nonempty (O m)] :
    ∑ o : ∀ m, O m, prodMass k.preference o = 1 :=
  sum_prodMass k.preference k.preference_sum

/-! ### Novelty -/

/-- The novelty weight of kind `m`: `½(a⁻¹ − a₀⁻¹)` (Da Costa et al. 2020
eq. 57, as `Concentrations.trial` has for one kind). -/
noncomputable def novelty (m : M) (o : O m) (s : S) : ℝ :=
  (1 / k.a m s o - 1 / k.aTotal m s) / 2

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] in
theorem novelty_nonneg (m : M) (o : O m) (s : S) : 0 ≤ k.novelty m o s := by
  have hpos := k.a_pos m s o
  have hle : k.a m s o ≤ k.aTotal m s :=
    Finset.single_le_sum (f := fun o' => k.a m s o') (fun o' _ => (k.a_pos m s o').le)
      (Finset.mem_univ o)
  have := one_div_le_one_div_of_le hpos hle
  unfold novelty
  linarith

/-- The novelty weight of a whole observation: the sum of its kinds'. -/
noncomputable def noveltyWhole (o : ∀ m, O m) (s : S) : ℝ := ∑ m, k.novelty m (o m) s

omit [Fintype S] [DecidableEq S] [DecidableEq M] in
theorem noveltyWhole_nonneg (o : ∀ m, O m) (s : S) : 0 ≤ k.noveltyWhole o s :=
  Finset.sum_nonneg fun m _ => k.novelty_nonneg m (o m) s

/-- **(DQ1, criterion 6.)** The novelty expected under a belief `q` over
states, for the whole observation, is the sum over kinds of the novelty
expected for each kind. This is the body of `Trial.noveltyStep` with `q` the
predicted state. There is no term for correlation between kinds. -/
theorem novelty_whole [∀ m, Nonempty (O m)] [∀ m, DecidableEq (O m)] (q : S → ℝ) :
    ∑ s, q s * ∑ o : ∀ m, O m, k.likelihood.joint s o * k.noveltyWhole o s =
      ∑ m, ∑ s, q s * ∑ a, k.likelihood.A m s a * k.novelty m a s := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [noveltyWhole, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ =>
    k.likelihood.sum_joint_mul s m (fun a => k.novelty m a s)

/-! ### Learning at the end of a trial -/

section Learn

variable (T : ℕ) (η : ℝ) (hη : 0 ≤ η)
  (ℓ : ℕ → ∀ m, O m → ℝ) (hℓ : ∀ τ m o, 0 ≤ ℓ τ m o)
  (X : ℕ → S → ℝ) (hX : ∀ τ s, 0 ≤ X τ s)

/-- **Learning per kind** over the steps `0 … T` of a trial. `ℓ τ m` is kind
`m`'s outcome vector at step `τ`; `X τ` the state estimate about step `τ`. -/
def learn : KindCounts S O where
  a := fun m s o => k.a m s o + η * ∑ τ ∈ Finset.range (T + 1), ℓ τ m o * X τ s
  a_pos := fun m s o => add_pos_of_pos_of_nonneg (k.a_pos m s o)
    (mul_nonneg hη (Finset.sum_nonneg fun τ _ => mul_nonneg (hℓ τ m o) (hX τ s)))
  c := fun m o => k.c m o + η * ∑ τ ∈ Finset.range (T + 1), ℓ τ m o
  c_pos := fun m o => add_pos_of_pos_of_nonneg (k.c_pos m o)
    (mul_nonneg hη (Finset.sum_nonneg fun τ _ => hℓ τ m o))

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [∀ m, Fintype (O m)] in
/-- No likelihood count decreases. -/
theorem le_learn_a (m : M) (s : S) (o : O m) :
    k.a m s o ≤ (k.learn T η hη ℓ hℓ X hX).a m s o :=
  le_add_of_nonneg_right
    (mul_nonneg hη (Finset.sum_nonneg fun τ _ => mul_nonneg (hℓ τ m o) (hX τ s)))

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [∀ m, Fintype (O m)] in
/-- No preference count decreases. -/
theorem le_learn_c (m : M) (o : O m) : k.c m o ≤ (k.learn T η hη ℓ hℓ X hX).c m o :=
  le_add_of_nonneg_right (mul_nonneg hη (Finset.sum_nonneg fun τ _ => hℓ τ m o))

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] in
/-- Where each kind's outcome vector sums to one, kind `m`'s total in state
`s` grows by the learning rate times the mass the estimates give `s`. -/
theorem learn_a_total (hℓ1 : ∀ τ m, ∑ o, ℓ τ m o = 1) (m : M) (s : S) :
    (k.learn T η hη ℓ hℓ X hX).aTotal m s =
      k.aTotal m s + η * ∑ τ ∈ Finset.range (T + 1), X τ s := by
  simp only [aTotal, learn, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.sum_mul, hℓ1 τ m, one_mul]

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] in
/-- Where each kind's outcome vector sums to one, kind `m`'s preference
total grows by the learning rate at each of the `T + 1` steps. -/
theorem learn_c_total (hℓ1 : ∀ τ m, ∑ o, ℓ τ m o = 1) (m : M) :
    (k.learn T η hη ℓ hℓ X hX).cTotal m = k.cTotal m + η * (T + 1) := by
  simp only [cTotal, learn, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [hℓ1]

omit [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [∀ m, Fintype (O m)] in
/-- **A kind's counts depend only on that kind's outcomes**, at the same
state estimate `X`. (The other kinds' outcomes do reach kind `m` through
`X`.) -/
theorem learn_a_congr (ℓ' : ℕ → ∀ m, O m → ℝ) (hℓ' : ∀ τ m o, 0 ≤ ℓ' τ m o) (m : M)
    (h : ∀ τ, ℓ τ m = ℓ' τ m) :
    (k.learn T η hη ℓ hℓ X hX).a m = (k.learn T η hη ℓ' hℓ' X hX).a m := by
  funext s o
  simp only [learn, h]

end Learn

/-! ### The trial that per-kind counts give -/

section Trial

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

variable [∀ m, DecidableEq (O m)] [∀ m, Nonempty (O m)]
  {U : Type*} {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] {T : ℕ}
  (F : ForwardModel S O₀ U) (E : Habit (Policy U T)) (β : PolicyTemperature) (hT : 0 < T)

/-- **The trial that per-kind counts give** (as `Concentrations.trial` for one
kind). Its outcome is a whole observation; its likelihood is the product over
kinds of the tables read from the counts; its preference is the product of
the per-kind preferences, the same at every step; its novelty weight is the
sum of the per-kind weights. Transitions and the first-state belief come from
`F`, and the habit is `E`. It does **not** form one table over whole
observations, which would be the other prior (see the header). -/
noncomputable def trial : Trial S (∀ m, O m) U T where
  gen := ⟨k.likelihood.whole F,
    Preference.constant (prodMass k.preference)
      (fun o => prodMass_nonneg (fun m a => (k.preference_pos m a).le) o), E⟩
  betaPrior := β
  horizon_pos := hT
  novelty := k.noveltyWhole
  novelty_nonneg := k.noveltyWhole_nonneg

/-- **(DQ1.) `G` for the trial that per-kind counts give.** From the belief
`b` under `π` at step `t`, with `q τ` the state predicted `τ + 1` steps on:
the sum over the steps left of each kind's risk and ambiguity, plus the total
correlation of the predicted outcomes at each step, less each kind's
novelty. -/
theorem trial_expectedFreeEnergy (o : ℕ → ∀ m, O m) (π : Policy U T) (t : ℕ) (ht : t < T)
    (b : Belief S) (hb : (k.trial F E β hT).beliefUnder o π t = some b) :
    (k.trial F E β hT).expectedFreeEnergy o π t =
      ↑(∑ τ : Fin (T - t),
        (∑ m, (k.likelihood.kindRisk
              (rolloutState (planningModel F b)
                (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy π t)) (τ.val + 1))
              k.preference m +
            k.likelihood.kindAmbiguity
              (rolloutState (planningModel F b)
                (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy π t)) (τ.val + 1)) m) +
          k.likelihood.totalCorrelation
            (rolloutState (planningModel F b)
              (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy π t)) (τ.val + 1)))) -
      ↑(∑ τ : Fin (T - t), ∑ m, ∑ s,
          rolloutState (planningModel F b)
            (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy π t)) (τ.val + 1) s *
          ∑ a, k.likelihood.A m s a * k.novelty m a s) := by
  unfold Trial.expectedFreeEnergy
  rw [hb]
  simp only [dif_pos ht]
  congr 1
  · exact k.likelihood.horizonEFE_whole (planningModel F b) (Nat.sub_pos_of_lt ht)
      (restOfPolicy π t) (fun _ => k.preference) (fun _ => k.preference_pos)
  · congr 1
    unfold Trial.noveltyFrom
    refine Finset.sum_congr rfl fun τ _ => ?_
    have := k.novelty_whole
      (rolloutState (planningModel F b)
        (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy π t)) (τ.val + 1))
    rw [← this]
    unfold Trial.noveltyStep
    rw [show planningModel (k.trial F E β hT).gen.model b =
      k.likelihood.whole (planningModel F b) from rfl, Modal.rolloutState_whole]
    rfl

variable [Fintype U] [DecidableEq U]

/-- **Learning from a run of that trial.** The state estimate is the run's
own (smoothed, weighted by the final posterior); each kind's outcome vector
at a step is the outcome of that kind that was observed. -/
noncomputable def learnTrial (η : ℝ) (hη : 0 ≤ η) (r : TrialRun (k.trial F E β hT)) :
    KindCounts S O :=
  k.learn T η hη (fun τ m a => if r.obs τ m = a then 1 else 0)
    (fun τ m a => by split_ifs <;> norm_num)
    r.stateEstimate r.stateEstimate_nonneg

/-- After a run, kind `m`'s total in state `s` has grown by the learning rate
times the mass the run's state estimates give `s`. -/
theorem learnTrial_a_total (η : ℝ) (hη : 0 ≤ η) (r : TrialRun (k.trial F E β hT))
    (m : M) (s : S) :
    (k.learnTrial F E β hT η hη r).aTotal m s =
      k.aTotal m s + η * ∑ τ ∈ Finset.range (T + 1), r.stateEstimate τ s :=
  k.learn_a_total T η hη _ _ _ _ (fun τ m => by simp) m s

end Trial

end KindCounts

end DarkTower.AIF
