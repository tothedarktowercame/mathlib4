import DarkTower.AIF.Stopping
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Forgetting and model reduction

Diagram queue DQ6 (`futon2 wm-defproject.clj`); pattern
`futon3 library/aif/counts-that-only-grow-stop-learning.flexiarg`; design
agreed with claude-11 (whistle r28, 2026-12-13). Joe, 2026-12-13: "this seems
like the kind of thing that we would want to include in Lean".

Learning by adding counts (`TrialLearning`) makes every trial matter less
than the one before. The literature has two remedies. A forgetting rate
multiplies the counts before each addition (Smith, Friston and Whyte 2022,
eq. 34, `refs/smith2022.txt:622–626`: `d' = ω·d + η·s`). Model reduction
compares the counts with a simpler prior between trials (Friston, Parr and
Zeidman 2018, eq. 12, `refs/friston2018bmr.txt:355–371`;
`spm_MDP_log_evidence.m`).

## Forgetting

* `ForgetRate`, `ForgetRates`: a rate in `(0, 1]` for each table.
* `Concentrations.forget`, `forget_one`.
* **What forgetting does to the trial the counts give**: nothing to the
  model or the preference (`forget_model_A`, `forget_model_B`,
  `forget_model_q₀`, `forget_preference`); it scales the habit
  (`forget_e_weight`), which changes no posterior or prior over policies
  (`extendedPolicyPosterior_scale`, `forget_e_posterior`); and it divides the
  novelty weight by the likelihood's rate (`forget_trial_novelty`). So
  forgetting by itself changes the novelty and the scale of the habit, and
  nothing else of the trial. No trial is run from forgotten counts alone:
  the next one is read from the forgotten counts plus what was observed, and
  there forgetting acts through how far that observation moves the counts
  (`entry_move_le`, `share_ge`).
* `Concentrations.learnForgetting`: learning with forgetting from the steps
  run (`learnSoftUpTo`; at the planned length and prior temperature that is
  `learnSoft`). Each table is the rate times the old counts plus what was
  observed (`learnForgetting_a/_b/_c/_d/_e`, `learnForgetting_c_total`); at
  rate 1 it is the learning already stated (`learnForgetting_one`). The
  first-state counts take the rate but add the estimate with no learning
  rate, as `learnSoft` and the reference do.
* `Level.ofForgettingTrial`: a level whose carried counts forget.
  `StoppingUpper.ofForgettingCounts`: the upper level of a pair likewise, so
  that `Level.stackStopping` gives a tower that forgets at every level
  (`Level.towerForgetting`).
* **What the rate buys** (`Forgetting.total`): with no forgetting the share
  of one trial in the total falls as `1/(n + 1)` (`total_one`,
  `share_one_le`); with a rate below one the total stays under a ceiling
  (`total_le_ceiling`), approaches it geometrically (`total_sub_ceiling`),
  and at or below it one trial keeps a share of at least `1 − ω`
  (`share_ge`); an entry of the model moves by at most the trial's share
  (`entry_move_le`).

## Model reduction

* `Reduction.logBeta`, `reducedPosterior`, `deltaF`: one Dirichlet column.
* `deltaF_self`: the full prior as reduced prior changes nothing.
* `logBeta_add_single`, `deltaF_one_observation`: **for a posterior one
  observation beyond the prior, the change in free energy is the log ratio
  of the two priors' predicted probabilities of that observation.** This
  fixes the sign: below 0 favours the reduced prior.
* `tableDeltaF`, `reduceTable`, `reduceTable_self`: a likelihood table
  column by column, with the prior table beside the counts (the reference's
  `a0`).

## Declared

* **Rate 0 is excluded**, so counts stay positive.
* **The share statements are about totals.** `learnForgetting_c_total` ties
  `Forgetting.total` to the preference counts, whose added mass is known. For
  the likelihood, the mass added to a state's column varies by trial (the
  estimate's mass on that state); `total` takes a sequence of masses for that
  reason, and the tie to `learnForgetting_a` is not proved.
* **Under forgetting an entry that is never observed decays towards 0**
  while staying positive, and its novelty grows without bound: the model
  comes to treat that outcome as nearly impossible and as very informative.
* **The War Machine's preference rate is 1** because the reference's update
  of the preference counts has no forgetting (futon2 `outer-makeup.edn`,
  decided 2026-12-10). Its likelihood, state, gain and habit rates are 9/10,
  so as configured only the preference table could be reduced (see the entry
  on model reduction below).
* **The invariance to scaling is for the habit as a weight** (`ln E` of the
  weight, Parr 2022 B.7 and B.9), which is what `Turn` reads. The expected
  log of a Dirichlet habit, `ψ(e) − ψ(Σe)`, is not invariant to scaling.
* **The policy type is fixed.** In the War Machine's code a policy first
  seen later enters the habit at an unforgotten seed, so the code's
  forgetting is not a uniform scaling; that cannot arise here.
* **The code forgets the habit inside an open trial** (claude-11's reading,
  r28: `task_learned_model.clj` `learned-e` replays the open trial's
  receipts). Here, as in Smith eq. 34 and Da Costa et al. 2020 eq. 21, the
  counts are fixed within a trial. The code change is held.
* **Model reduction is exact only for counts that are the prior plus
  data.** After forgetting at a rate below one, posterior minus prior is not
  the data, and `deltaF` against the original prior is not a log evidence
  ratio. Reduce only tables whose rate is 1; carrying a forgotten prior has
  no source.
* **Not stated:** which reduced priors are proposed (the reference's
  mutual-information direction and its sparsity rule,
  `spm_MDP_VB_prune.m`); its summing of the counts over independent factors
  before reducing and spreading them back after (`:58–64`, `:120–124`); its averaging of full and reduced when the
  threshold is 0; its replay under the reduced model
  (`spm_MDP_VB_sleep.m`); its offset of 1/32 on every count and its clipping
  of the reduced posterior at 0 (`reduceTable` assumes it positive);
  reduction of the other tables (the formula is the same); the general
  statement of `deltaF` for any number of observations (it follows from
  `logBeta_add_single` by induction); any relation to the older census
  module `ModelReductionRelations` (a prototype over scans, in list form).
* The precision's rate (`LikelihoodPrecision`) is not forgotten; the book's
  update has no forgetting rate.
* Forgetting for per-kind counts (`ModalLearning.KindCounts`) is the same
  definition kind by kind and is not assembled here (DQ14).
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

universe u

set_option linter.unusedSectionVars false

/-! ## Rates -/

/-- **A forgetting rate** `ω`: above 0 and at most 1. Rate 1 is no
forgetting (Smith, Friston and Whyte 2022, eq. 34). -/
structure ForgetRate where
  val : ℝ
  pos : 0 < val
  le_one : val ≤ 1

/-- No forgetting. -/
def ForgetRate.one : ForgetRate := ⟨1, one_pos, le_rfl⟩

/-- One rate for each table of counts. -/
structure ForgetRates where
  a : ForgetRate
  b : ForgetRate
  c : ForgetRate
  d : ForgetRate
  e : ForgetRate

/-- No table forgets. -/
def ForgetRates.one : ForgetRates :=
  ⟨ForgetRate.one, ForgetRate.one, ForgetRate.one, ForgetRate.one, ForgetRate.one⟩

/-! ## Scaling the habit changes no choice -/

section HabitScale

variable {P : Type*}

theorem extendedPolicyWeight_scale (t : PolicyTemperature) (E E' : Habit P) (k : ℝ)
    (hk : 0 < k) (h : ∀ π, E'.weight π = k * E.weight π) (F G : P → EReal) (π : P) :
    extendedPolicyWeight t E' F G π = ENNReal.ofReal k * extendedPolicyWeight t E F G π := by
  simp only [extendedPolicyWeight, h, ENNReal.ofReal_mul hk.le, mul_assoc]

/-- **Scaling every habit weight by the same positive factor leaves the
posterior over policies as it was.** The same statement with `F = 0` is the
prior over policies. -/
theorem extendedPolicyPosterior_scale [Fintype P] (t : PolicyTemperature) (E E' : Habit P)
    (k : ℝ) (hk : 0 < k) (h : ∀ π, E'.weight π = k * E.weight π) (F G : P → EReal) (π : P) :
    extendedPolicyPosterior t E' F G π = extendedPolicyPosterior t E F G π := by
  simp only [extendedPolicyPosterior]
  rw [extendedPolicyWeight_scale t E E' k hk h F G π,
    Finset.sum_congr rfl fun π' _ => extendedPolicyWeight_scale t E E' k hk h F G π',
    ← Finset.mul_sum]
  exact ENNReal.mul_div_mul_left _ _ (by simp [hk]) ENNReal.ofReal_ne_top

end HabitScale

/-! ## Forgetting -/

namespace Concentrations

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O] {T : ℕ}
  (c : Concentrations S O U T) (ρ : ForgetRates)

/-- **The counts after forgetting**: every count of a table times that
table's rate. -/
def forget : Concentrations S O U T where
  a := ⟨fun o s => ρ.a.val * c.a.conc o s, fun o s => mul_pos ρ.a.pos (c.a.pos o s)⟩
  b := fun u s s' => ρ.b.val * c.b u s s'
  b_pos := fun u s s' => mul_pos ρ.b.pos (c.b_pos u s s')
  c := fun o => ρ.c.val * c.c o
  c_pos := fun o => mul_pos ρ.c.pos (c.c_pos o)
  d := fun s => ρ.d.val * c.d s
  d_pos := fun s => mul_pos ρ.d.pos (c.d_pos s)
  e := ⟨fun π => ρ.e.val * c.e.weight π, fun π => mul_nonneg ρ.e.pos.le (c.e.nonneg π)⟩

/-- At rate 1 nothing is forgotten. -/
theorem forget_one : c.forget ForgetRates.one = c := by
  obtain ⟨⟨a, ha⟩, b, hb, cc, hc, d, hd, ⟨e, he⟩⟩ := c
  simp [forget, ForgetRates.one, ForgetRate.one]

variable [Nonempty S] [Nonempty O]

/-- Forgetting leaves the likelihood read from the counts as it was. -/
theorem forget_model_A : (c.forget ρ).model.A = c.model.A := by
  funext s o
  show ρ.a.val * c.a.conc o s / ∑ o', ρ.a.val * c.a.conc o' s = c.a.conc o s / ∑ o', c.a.conc o' s
  rw [← Finset.mul_sum, mul_div_mul_left _ _ ρ.a.pos.ne']

/-- Forgetting leaves the transitions read from the counts as they were. -/
theorem forget_model_B : (c.forget ρ).model.B = c.model.B := by
  funext u s s'
  show ρ.b.val * c.b u s s' / ∑ s'', ρ.b.val * c.b u s s'' = c.b u s s' / ∑ s'', c.b u s s''
  rw [← Finset.mul_sum, mul_div_mul_left _ _ ρ.b.pos.ne']

/-- Forgetting leaves the first-state belief read from the counts as it
was. -/
theorem forget_model_q₀ : (c.forget ρ).model.q₀ = c.model.q₀ := by
  funext s
  show ρ.d.val * c.d s / ∑ s', ρ.d.val * c.d s' = c.d s / ∑ s', c.d s'
  rw [← Finset.mul_sum, mul_div_mul_left _ _ ρ.d.pos.ne']

/-- Forgetting leaves the preference read from the counts as it was. -/
theorem forget_preference : (c.forget ρ).preference = c.preference := by
  show Preference.constant (fun o => ρ.c.val * c.c o / ∑ o', ρ.c.val * c.c o') _ =
    Preference.constant (fun o => c.c o / ∑ o', c.c o') _
  congr 1
  funext o
  rw [← Finset.mul_sum, mul_div_mul_left _ _ ρ.c.pos.ne']

/-- Forgetting scales the habit. -/
theorem forget_e_weight (π : Policy U T) :
    (c.forget ρ).e.weight π = ρ.e.val * c.e.weight π := rfl

/-- **Forgetting divides the novelty weight by the likelihood's rate**: the
counts are held less firmly, so one more count would change more. -/
theorem forget_trial_novelty (β : PolicyTemperature) (hT : 0 < T) (o : O) (s : S) :
    ((c.forget ρ).trial β hT).novelty o s = (c.trial β hT).novelty o s / ρ.a.val := by
  show (1 / (ρ.a.val * c.a.conc o s) - 1 / ∑ o', ρ.a.val * c.a.conc o' s) / 2 =
    (1 / c.a.conc o s - 1 / ∑ o', c.a.conc o' s) / 2 / ρ.a.val
  rw [← Finset.mul_sum]
  have h1 : c.a.conc o s ≠ 0 := (c.a.pos o s).ne'
  have h2 : (∑ o', c.a.conc o' s) ≠ 0 :=
    (Finset.sum_pos (fun o' _ => c.a.pos o' s) Finset.univ_nonempty).ne'
  have h3 : ρ.a.val ≠ 0 := ρ.a.pos.ne'
  field_simp

/-- **With the habit scaled, the posterior over policies is the same**, from
any beliefs, `F` and `G`: forgetting the habit by itself changes no choice. -/
theorem forget_e_posterior [Fintype U] (t : PolicyTemperature) (F G : Policy U T → EReal)
    (π : Policy U T) :
    extendedPolicyPosterior t (c.forget ρ).e F G π = extendedPolicyPosterior t c.e F G π :=
  extendedPolicyPosterior_scale t c.e (c.forget ρ).e ρ.e.val ρ.e.pos (fun _ => rfl) F G π

section Learn

variable [Fintype U] [DecidableEq U] (x : Trial S O U T) (η : ℝ) (hη : 0 ≤ η)
  {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ)
  (ℓ : ℕ → O → ℝ) (hℓ : ∀ t o, 0 ≤ ℓ t o)

/-- **Learning with forgetting, from the steps `0 … n` of a trial**: the
counts as they stood before the trial are forgotten once, and what the trial
observed is added. The trial `x` is the one that was run, read from the
counts before forgetting, so beliefs and novelty during the trial do not see
the rates (Smith, Friston and Whyte 2022, eq. 34: `d' = ω·d + η·s`). The
first-state counts take their rate and add the estimate with no learning
rate, as `learnSoftUpTo` and the reference do. -/
noncomputable def learnForgetting (β : PolicyTemperature) (n : ℕ) : Concentrations S O U T :=
  (c.forget ρ).learnSoftUpTo x η hη K hK ξ ℓ hℓ β n

/-- At rate 1 for every table it is learning without forgetting. -/
theorem learnForgetting_one (β : PolicyTemperature) (n : ℕ) :
    c.learnForgetting ForgetRates.one x η hη K hK ξ ℓ hℓ β n =
      c.learnSoftUpTo x η hη K hK ξ ℓ hℓ β n := by
  unfold learnForgetting
  rw [c.forget_one]

theorem learnForgetting_b (β : PolicyTemperature) (n : ℕ) (u : U) (s s' : S) :
    (c.learnForgetting ρ x η hη K hK ξ ℓ hℓ β n).b u s s' =
      ρ.b.val * c.b u s s' + η * x.softTransitionCountUpTo K hK ξ β n u s s' := rfl

theorem learnForgetting_c (β : PolicyTemperature) (n : ℕ) (o : O) :
    (c.learnForgetting ρ x η hη K hK ξ ℓ hℓ β n).c o =
      ρ.c.val * c.c o + η * ∑ τ ∈ Finset.range (n + 1), ℓ τ o := rfl

theorem learnForgetting_d (β : PolicyTemperature) (n : ℕ) (s : S) :
    (c.learnForgetting ρ x η hη K hK ξ ℓ hℓ β n).d s =
      ρ.d.val * c.d s + x.softStateEstimateUpTo K hK ξ β n 0 s := rfl

theorem learnForgetting_e (β : PolicyTemperature) (n : ℕ) (π : Policy U T) :
    (c.learnForgetting ρ x η hη K hK ξ ℓ hℓ β n).e.weight π =
      ρ.e.val * c.e.weight π + η * x.softPosteriorAt K hK ξ β n π := rfl

/-- The likelihood counts: the forgotten table with the trial's pairs
accumulated. -/
theorem learnForgetting_a (β : PolicyTemperature) (n : ℕ) :
    (c.learnForgetting ρ x η hη K hK ξ ℓ hℓ β n).a =
      DirichletLearning.accumulate (c.forget ρ).a (x.softPairsUpTo K hK ξ ℓ β n η)
        (x.softPairsUpTo_nonneg K hK ξ ℓ hℓ β n η hη) := rfl

/-- **The total of the preference counts after a trial**: the rate times the
old total, plus the learning rate times the weight of what was read. -/
theorem learnForgetting_c_total (β : PolicyTemperature) (n : ℕ) :
    ∑ o, (c.learnForgetting ρ x η hη K hK ξ ℓ hℓ β n).c o =
      ρ.c.val * (∑ o, c.c o) + η * ∑ τ ∈ Finset.range (n + 1), ∑ o, ℓ τ o := by
  simp only [learnForgetting_c, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]

end Learn

end Concentrations

/-! ## A level that forgets between its runs -/

section ForgettingLevel

variable {S O U : Type u} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] {T : ℕ} [Nonempty S] [Nonempty O]

/-- **A trial that ends on a condition and forgets between runs is a level.**
As `Level.ofStoppingTrial`; the counts it carries to its next run are the
counts before the run, forgotten once, with what the run observed added. -/
noncomputable def Level.ofForgettingTrial (β : PolicyTemperature) (hT : 0 < T) (η : ℝ)
    (hη : 0 ≤ η) (ρ : ForgetRates) (test : (S → ℝ) → Prop) : Level S where
  State := Concentrations S O U T
  prior := fun c => initialBeliefAsBelief (c.trial β hT).gen.model
  Run := fun c h =>
    StoppedRun ((c.trial β hT).withInitial h.first.p h.first.nonneg h.first.sum_one) test
  estimate := fun r => r.halt.estimate
  estimate_nonneg := fun r s => r.halt.estimate_nonneg s
  steps := fun r => r.halt.stop + 1
  totalSteps := fun r => r.halt.stop + 1
  next := fun {c} {_} r => (c.forget ρ).learnFromStopped η hη r

/-- With no forgetting it carries what `Level.ofStoppingTrial` carries. -/
theorem Level.ofForgettingTrial_one_next (β : PolicyTemperature) (hT : 0 < T) (η : ℝ)
    (hη : 0 ≤ η) (test : (S → ℝ) → Prop) (c : Concentrations S O U T) (h : HandedDown S)
    (r : StoppedRun ((c.trial β hT).withInitial h.first.p h.first.nonneg h.first.sum_one) test) :
    (Level.ofForgettingTrial (O := O) (U := U) (T := T) β hT η hη ForgetRates.one test).next
        (c := c) (h := h) r =
      (Level.ofStoppingTrial (O := O) (U := U) (T := T) β hT η hη test).next
        (c := c) (h := h) r := by
  show (c.forget ForgetRates.one).learnFromStopped η hη r = c.learnFromStopped η hη r
  rw [c.forget_one]

/-- **Counts with the one-kind link are an upper level that forgets.** As
`StoppingUpper.ofCounts`, learning from the counts forgotten once. -/
noncomputable def StoppingUpper.ofForgettingCounts {S₂ O₂ U₂ S₁ : Type u} {T₂ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
    [Fintype S₁] [Nonempty S₂] [Nonempty O₂] [DecidableEq S₁]
    (L : Link O₂ S₁) (β : PolicyTemperature) (hT : 0 < T₂) (η : ℝ) (hη : 0 ≤ η)
    (ρ : ForgetRates) : StoppingUpper S₂ O₂ U₂ S₁ S₁ T₂ where
  State := Concentrations S₂ O₂ U₂ T₂
  trial := fun c => c.trial β hT
  join := L.join
  learn := fun c h βn n X hX =>
    (c.forget ρ).learnSoftUpTo
      ((c.trial β hT).withInitial h.first.p h.first.nonneg h.first.sum_one) η hη
      (L.kernel ((c.trial β hT).withInitial h.first.p h.first.nonneg
        h.first.sum_one).gen.model.A)
      (L.kernel_nonneg _ ((c.trial β hT).withInitial h.first.p h.first.nonneg
        h.first.sum_one).gen.model.A_nonneg)
      X (fun t => L.ascend (X t)) (fun t o => L.ascend_nonneg _ (hX t) o) βn n

/-- With no forgetting it is `StoppingUpper.ofCounts`. -/
theorem StoppingUpper.ofForgettingCounts_one {S₂ O₂ U₂ S₁ : Type u} {T₂ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
    [Fintype S₁] [Nonempty S₂] [Nonempty O₂] [DecidableEq S₁]
    (L : Link O₂ S₁) (β : PolicyTemperature) (hT : 0 < T₂) (η : ℝ) (hη : 0 ≤ η) :
    StoppingUpper.ofForgettingCounts (S₂ := S₂) (U₂ := U₂) L β hT η hη ForgetRates.one =
      StoppingUpper.ofCounts (S₂ := S₂) (U₂ := U₂) L β hT η hη := by
  unfold StoppingUpper.ofForgettingCounts StoppingUpper.ofCounts
  simp only [Concentrations.forget_one]

/-- **A tower of `n + 1` levels that forgets at every level**, each with the
stopping test. -/
noncomputable def Level.towerForgetting (L : Link O S) (β : PolicyTemperature) (hT : 0 < T)
    (η : ℝ) (hη : 0 ≤ η) (ρ : ForgetRates) (test : (S → ℝ) → Prop) : ℕ → Level S
  | 0 => Level.ofForgettingTrial (O := O) (U := U) (T := T) β hT η hη ρ test
  | n + 1 => (Level.towerForgetting L β hT η hη ρ test n).stackStopping
      (StoppingUpper.ofForgettingCounts (U₂ := U) (T₂ := T) L β hT η hη ρ) test

end ForgettingLevel

/-! ## What the rate buys: the totals -/

namespace Forgetting

/-- **The total of a table's column over trials**: each trial multiplies the
total by the rate `ω` and adds the mass `m k` it observed. -/
def total (ω : ℝ) (m : ℕ → ℝ) (t₀ : ℝ) : ℕ → ℝ
  | 0 => t₀
  | n + 1 => ω * total ω m t₀ n + m n

/-- With no forgetting the total is the start plus everything added. -/
theorem total_one (m : ℕ → ℝ) (t₀ : ℝ) (n : ℕ) :
    total 1 m t₀ n = t₀ + ∑ k ∈ Finset.range n, m k := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, ih, Finset.sum_range_succ]; ring

/-- **Counts that only grow stop learning**: with no forgetting and the same
mass `m` added each trial, the share of trial `n`'s counts in the total after
it is at most `1/(n + 1)`. -/
theorem share_one_le (m t₀ : ℝ) (hm : 0 ≤ m) (ht : 0 < t₀) (n : ℕ) :
    m / total 1 (fun _ => m) t₀ (n + 1) ≤ 1 / (n + 1) := by
  rw [total_one]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hpos : (0 : ℝ) < t₀ + ((n + 1 : ℕ) : ℝ) * m := by
    have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * m := mul_nonneg (Nat.cast_nonneg _) hm
    linarith
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hpos hn]
  push_cast
  nlinarith

/-- **With a rate below one the total stays under a ceiling**: if no trial
adds more than `M` and the total starts at or below `M/(1 − ω)`, it stays
there. -/
theorem total_le_ceiling (ω : ℝ) (hω : 0 ≤ ω) (hω1 : ω < 1) (m : ℕ → ℝ) (M : ℝ)
    (hm : ∀ k, m k ≤ M) (t₀ : ℝ) (ht : t₀ ≤ M / (1 - ω)) (n : ℕ) :
    total ω m t₀ n ≤ M / (1 - ω) := by
  have h1 : 0 < 1 - ω := by linarith
  induction n with
  | zero => exact ht
  | succ n ih =>
    simp only [total]
    rw [le_div_iff₀ h1] at ih ⊢
    nlinarith [hm n, mul_le_mul_of_nonneg_left ih hω]

/-- With the same mass each trial, the distance of the total from the
ceiling `m/(1 − ω)` shrinks by the factor `ω` every trial. -/
theorem total_sub_ceiling (ω : ℝ) (hω1 : ω ≠ 1) (m t₀ : ℝ) (n : ℕ) :
    total ω (fun _ => m) t₀ n - m / (1 - ω) = ω ^ n * (t₀ - m / (1 - ω)) := by
  have h1 : (1 - ω) ≠ 0 := sub_ne_zero.mpr (Ne.symm hω1)
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have : total ω (fun _ => m) t₀ n = ω ^ n * (t₀ - m / (1 - ω)) + m / (1 - ω) := by linarith
    simp only [total, this, pow_succ]
    field_simp
    ring

/-- **At or below the ceiling one trial keeps a share of at least `1 − ω`**:
with a rate below one, a trial that adds `m` to a total `t ≤ m/(1 − ω)` makes
up at least the fraction `1 − ω` of the new total. -/
theorem share_ge (ω m t : ℝ) (hω : 0 < ω) (hω1 : ω < 1) (hm : 0 < m) (ht : 0 ≤ t)
    (hceil : t ≤ m / (1 - ω)) : 1 - ω ≤ m / (ω * t + m) := by
  have h1 : 0 < 1 - ω := by linarith
  have hden : 0 < ω * t + m := by positivity
  rw [le_div_iff₀ h1] at hceil
  rw [le_div_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_left hceil hω.le]

/-- **An entry of the model moves by at most the trial's share.** An entry
`a/t` of a column with total `t`, after forgetting at rate `ω` and adding
`δ` to the entry out of `m` added to the column, moves by at most
`m/(ω·t + m)`. -/
theorem entry_move_le (ω a t δ m : ℝ) (hω : 0 < ω) (ha : 0 ≤ a) (hat : a ≤ t) (ht : 0 < t)
    (hδ : 0 ≤ δ) (hδm : δ ≤ m) :
    |(ω * a + δ) / (ω * t + m) - a / t| ≤ m / (ω * t + m) := by
  have hm : 0 ≤ m := le_trans hδ hδm
  have hden : 0 < ω * t + m := by positivity
  have key : (ω * a + δ) / (ω * t + m) - a / t = (δ * t - m * a) / (t * (ω * t + m)) := by
    field_simp
    ring
  have hm' : m / (ω * t + m) = m * t / (t * (ω * t + m)) := by
    field_simp
  rw [key, hm', abs_le]
  have hD : 0 < t * (ω * t + m) := mul_pos ht hden
  constructor
  · rw [neg_le, ← neg_div, div_le_div_iff_of_pos_right hD]
    nlinarith [mul_nonneg hδ ht.le, mul_le_mul_of_nonneg_left hat hm]
  · rw [div_le_div_iff_of_pos_right hD]
    nlinarith [mul_nonneg hm ha, mul_le_mul_of_nonneg_right hδm ht.le]

end Forgetting

/-! ## Model reduction for one Dirichlet column -/

namespace Reduction

variable {ι : Type*} [Fintype ι]

/-- The logarithm of the multivariate beta function of a column of counts:
`Σ ln Γ(a_i) − ln Γ(Σ a_i)`. -/
noncomputable def logBeta (a : ι → ℝ) : ℝ :=
  ∑ i, Real.log (Real.Gamma (a i)) - Real.log (Real.Gamma (∑ i, a i))

/-- **The reduced posterior**: the posterior counts, plus the reduced prior,
minus the full prior (Friston, Parr and Zeidman 2018, eq. 12;
`spm_MDP_log_evidence.m`: `sA = qA + rA - pA`). -/
def reducedPosterior (post prior reduced : ι → ℝ) : ι → ℝ :=
  fun i => post i + reduced i - prior i

/-- **The change in free energy**: the negative log evidence of the reduced
model against the full one (the same expression in the paper's eq. 12 and in
`spm_MDP_log_evidence.m`). Below 0 the reduced prior explains the counts
better. -/
noncomputable def deltaF (post prior reduced : ι → ℝ) : ℝ :=
  logBeta post + logBeta reduced - logBeta prior -
    logBeta (reducedPosterior post prior reduced)

/-- Reducing to the full prior changes nothing. -/
theorem reducedPosterior_self (post prior : ι → ℝ) :
    reducedPosterior post prior prior = post := by
  funext i
  simp [reducedPosterior]

theorem deltaF_self (post prior : ι → ℝ) : deltaF post prior prior = 0 := by
  unfold deltaF
  rw [reducedPosterior_self]
  ring

variable [DecidableEq ι]

/-- One more count of outcome `i` changes the log beta function by the log
of the probability the counts gave `i`. -/
theorem logBeta_add_single (a : ι → ℝ) (ha : ∀ i, 0 < a i) (i : ι) :
    logBeta (fun j => a j + if j = i then 1 else 0) - logBeta a =
      Real.log (a i / ∑ j, a j) := by
  have hsum : 0 < ∑ j, a j := Finset.sum_pos (fun j _ => ha j) ⟨i, Finset.mem_univ i⟩
  have hterm : ∀ j, Real.log (Real.Gamma (a j + if j = i then 1 else 0)) =
      Real.log (Real.Gamma (a j)) + if j = i then Real.log (a i) else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [if_true]
      rw [Real.Gamma_add_one (ha j).ne', Real.log_mul (ha j).ne' (Real.Gamma_pos_of_pos (ha j)).ne']
      ring
    · simp [hj]
  have htot : ∑ j, (a j + if j = i then (1 : ℝ) else 0) = (∑ j, a j) + 1 := by
    simp [Finset.sum_add_distrib]
  unfold logBeta
  rw [Finset.sum_congr rfl fun j _ => hterm j, htot, Finset.sum_add_distrib,
    Real.Gamma_add_one hsum.ne', Real.log_mul hsum.ne' (Real.Gamma_pos_of_pos hsum).ne',
    Real.log_div (ha i).ne' hsum.ne']
  simp
  ring

/-- **For a posterior one observation beyond the prior, the change in free
energy is the log ratio of the two models' predicted probabilities of that
observation**: the full prior's over the reduced prior's. It is negative
exactly when the reduced prior gave the observation more probability. -/
theorem deltaF_one_observation (prior reduced : ι → ℝ) (hp : ∀ i, 0 < prior i)
    (hr : ∀ i, 0 < reduced i) (i : ι) :
    deltaF (fun j => prior j + if j = i then 1 else 0) prior reduced =
      Real.log (prior i / ∑ j, prior j) - Real.log (reduced i / ∑ j, reduced j) := by
  have hred : reducedPosterior (fun j => prior j + if j = i then 1 else 0) prior reduced =
      fun j => reduced j + if j = i then 1 else 0 := by
    funext j
    simp only [reducedPosterior]
    ring
  unfold deltaF
  rw [hred, ← logBeta_add_single prior hp i, ← logBeta_add_single reduced hr i]
  ring

/-! ### A likelihood table, column by column -/

variable {O S : Type*} [Fintype O]

/-- The change in free energy for the column of state `s` of a likelihood
table: posterior counts, the prior they were learned from, and a proposed
reduced prior. -/
noncomputable def tableDeltaF (post prior reduced : DirichletLearning.DirichletParams O S)
    (s : S) : ℝ :=
  deltaF (fun o => post.conc o s) (fun o => prior.conc o s) (fun o => reduced.conc o s)

open Classical in
/-- **Reducing a likelihood table**: each column whose change in free energy
is below `−θ` takes the reduced posterior as its counts and the reduced prior
as its prior; the other columns are kept (`spm_MDP_VB_prune.m`: `j = F < -T`).
The reduced posterior must be positive, which is assumed. -/
noncomputable def reduceTable (post prior reduced : DirichletLearning.DirichletParams O S)
    (θ : ℝ) (hpos : ∀ o s, 0 < post.conc o s + reduced.conc o s - prior.conc o s) :
    DirichletLearning.DirichletParams O S × DirichletLearning.DirichletParams O S :=
  (⟨fun o s => if tableDeltaF post prior reduced s < -θ
      then post.conc o s + reduced.conc o s - prior.conc o s else post.conc o s,
    fun o s => by split_ifs; exacts [hpos o s, post.pos o s]⟩,
   ⟨fun o s => if tableDeltaF post prior reduced s < -θ
      then reduced.conc o s else prior.conc o s,
    fun o s => by split_ifs; exacts [reduced.pos o s, prior.pos o s]⟩)

/-- Proposing the full prior as the reduced one keeps the table, at any
threshold that is not negative. -/
theorem reduceTable_self (post prior : DirichletLearning.DirichletParams O S) (θ : ℝ)
    (hθ : 0 ≤ θ) (hpos : ∀ o s, 0 < post.conc o s + prior.conc o s - prior.conc o s) :
    reduceTable post prior prior θ hpos = (post, prior) := by
  have h : ∀ s, ¬ tableDeltaF post prior prior s < -θ := fun s => by
    unfold tableDeltaF
    rw [deltaF_self]
    linarith
  unfold reduceTable
  refine Prod.ext (DirichletLearning.ext fun o s => ?_) (DirichletLearning.ext fun o s => ?_)
  · simp [h s]
  · simp [h s]

end Reduction

end DarkTower.AIF
