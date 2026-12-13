import DarkTower.AIF.Smoothing
import DarkTower.AIF.Learning

/-!
# A trial and what is learned at its end, stated over the census terms

`DarkTower.AIF.Turn` states one turn of a trial whose model is fixed. This
module states the trial as a whole and the step between one trial and the
next. Friston et al. 2017 (`refs/friston2017.txt:716–721`): "at the end of
each sequence of observations (i.e., trial of observation epochs), the
expected (concentration) parameters are updated to mediate learning over
trials". "Trial" here is that term. It is not a test run of a machine.

## What is stated

* **Concentrations** (`Concentrations`): the counts `a` (likelihood), `b`
  (transitions), `c` (preferences), `d` (initial state) and the habit `e`. The model a trial
  uses is their normalised read, `A := E_Q[A] = a ⊘ a₀` (Da Costa et al.
  2020, notation table, `refs/dacosta2020.txt:342`), and likewise for `B`
  and `D` (`Concentrations.model`). The preferences are the normalised read of
  `c`, the same at every step (`Concentrations.preference`). Within a trial the model does not change:
  every turn of `Concentrations.trial` reads the same `Trial`.
* **A run of a trial** (`TrialRun`): the observations the world supplied
  (`T + 1` of them are read: one before each action and one after the last)
  and, for each of the `T` turns, a result of that turn (`Trial.Yields`).
* **What the run leaves behind**: the posterior over policies at the last
  step, after the observation that follows the last action
  (`TrialRun.finalPosterior`), and the state estimate at each step, the
  posterior-weighted average of the beliefs under each policy
  (`TrialRun.stateEstimate`; Da Costa et al. 2020 eq. (12),
  `refs/dacosta2020.txt:697–705`).
* **Learning** (`Concentrations.learn`):
  - `a ← a + Σ_τ o_τ ⊗ s_τ` (Da Costa et al. 2020 eq. (21),
    `refs/dacosta2020.txt:943–955`), by the census carrier
    `DirichletLearning.accumulate`;
  - `b_u ← b_u + Σ_τ Σ_π δ_{u,π_τ} Q(π) (s^π_{τ+1} ⊗ s^π_τ)` (eq. (32),
    `refs/dacosta2020.txt:1254–1258`);
  - `c ← c + Σ_τ o_τ` (Parr, Pezzulo & Friston 2022 eq. B.12,
    `refs/parr2022.txt:12695–12702`);
  - `d ← d + s_1` (eq. (33)), by the census term `initialPriorLearning`;
  - `e ← e + Q(π)` (book eq. B.12), by the census term `Habit.accumulate`.
  As in the reference (`spm_MDP_VB_X.m:1112–1175`, read 2026-12-13): the
  increments of `a`, `b`, `c` and `e` are scaled by a learning rate `η`
  (`eta`), and that of `d` is not; the beliefs used are the smoothed ones
  (`Smoothing`), read after every observation of the trial; in `b` each
  policy's pair of beliefs is weighted by that policy's posterior at the
  later step.
  The next trial is `Concentrations.trial` of the learned concentrations.

## What is proved

* The model read from concentrations is a forward model (its rows sum to 1;
  carried in the type), and it is the normalised read
  (`model_A`, `model_B`, `model_q₀`).
* The preferences read from `c` are a distribution at every step
  (`preference_isCanonical`).
* No count decreases in learning (`le_learn_a`, `le_learn_b`, `le_learn_c`,
  `le_learn_d`, `le_learn_e`), and a trial of `T` actions adds exactly
  `η·(T + 1)` to the total of `c`, `η` per observation (`learn_c_total`).
* Learning reaches the next trial only through the concentrations: the prior
  temperature is carried over unchanged (`learn_trial_betaPrior`).

## What this module does not claim

* Nothing here is about the War Machine's code or records.
* C is learned from counts (Joe, 2026-12-13: "I do want it to be learned").
  `AIF.Learning` still carries preference change as a proposal adopted by
  ruling, with no update; that module is not changed here and is superseded
  on this point. What the outcomes of C are, how its counts are seeded, and
  whether it is read as the mean (here) or through digamma functions as in
  SPM, are tuning still to be attended to.
* The reference adds a count only where the prior count is positive
  (`da.*(a > 0)` and the like). Every count in `Concentrations` is positive,
  so the mask removes nothing here; a model with structural zeros in its
  counts is not expressible. Preference counts per step (`c` with a column
  per step, `:1151–1153`) are not stated: `c` here is one vector.
* In `b` the reference multiplies each policy's two smoothed marginals. The
  exact pairwise belief about consecutive states is not used, there or here.
* For `b` the sources differ and the reference code is what is stated. Da
  Costa et al. 2020 eq. (32) weights each policy's pair by `Q(π)`; the code
  weights it by the policy posterior at the later step, `u(k,t)`
  (`spm_MDP_VB_X.m:1136`); book eq. B.12 writes `b` per policy with no
  weighting. Where the posterior does not change within the trial the first
  two agree.
* `learn_c_total` is for hard observations. Under a link the reference adds
  to `c` the outcomes passed up (`:1150`), which need not sum to 1.
* The final posterior used for `e`, `d` and `a` is `σ(ln E − F)`, with
  `G = 0` at the last step (see `Turn`). The reference's `u(:,T)` includes a
  term of `G` for the last step itself (`for j = t:S`, `:906`).
* How the world produces the observations from the executed actions is not
  stated; `TrialRun` takes the observations as given.
* That the state estimates sum to 1 (it needs the posterior to sum to 1 over
  policies not ruled out), and so that a trial adds exactly `η·(T + 1)`
  counts to `a`, is not proved.
* Forgetting or decay of counts, and Bayesian model reduction between
  trials, are not stated.
* The nesting of two levels is not in this module.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]

/-! ## Concentrations and the model read from them -/

/-- The learned counts: `a` for the likelihood, `b` for the transitions, `d`
for the initial state, `c` for the preferences, and the habit `e` over policies
of length `T`. -/
structure Concentrations (S O U : Type*) (T : ℕ) where
  a : DirichletLearning.DirichletParams O S
  /-- `b u s s'`: the count for the move from `s` to `s'` under action `u`. -/
  b : U → S → S → ℝ
  b_pos : ∀ u s s', 0 < b u s s'
  c : O → ℝ
  c_pos : ∀ o, 0 < c o
  d : S → ℝ
  d_pos : ∀ s, 0 < d s
  e : Habit (Policy U T)

namespace Concentrations

variable {T : ℕ} [Nonempty S] [Nonempty O] (c : Concentrations S O U T)

/-- The forward model read from the counts: each count divided by the total
of its column (`A := a ⊘ a₀`, Da Costa et al. 2020, notation table). -/
noncomputable def model : ForwardModel S O U where
  A := fun s o => c.a.conc o s / ∑ o', c.a.conc o' s
  A_nonneg := fun s o => div_nonneg (c.a.pos o s).le
    (Finset.sum_nonneg fun o' _ => (c.a.pos o' s).le)
  A_colsum := fun s => by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun o' _ => c.a.pos o' s) Finset.univ_nonempty).ne'
  B := fun u s s' => c.b u s s' / ∑ s'', c.b u s s''
  B_nonneg := fun u s s' => div_nonneg (c.b_pos u s s').le
    (Finset.sum_nonneg fun s'' _ => (c.b_pos u s s'').le)
  B_rowsum := fun u s => by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun s'' _ => c.b_pos u s s'') Finset.univ_nonempty).ne'
  q₀ := fun s => c.d s / ∑ s', c.d s'
  q₀_nonneg := fun s => div_nonneg (c.d_pos s).le
    (Finset.sum_nonneg fun s' _ => (c.d_pos s').le)
  q₀_sum := by
    rw [← Finset.sum_div]
    exact div_self (Finset.sum_pos (fun s' _ => c.d_pos s') Finset.univ_nonempty).ne'

theorem model_A (s : S) (o : O) :
    c.model.A s o = c.a.conc o s / ∑ o', c.a.conc o' s := rfl

theorem model_B (u : U) (s s' : S) :
    c.model.B u s s' = c.b u s s' / ∑ s'', c.b u s s'' := rfl

theorem model_q₀ (s : S) : c.model.q₀ s = c.d s / ∑ s', c.d s' := rfl

omit [Fintype S] [DecidableEq S] [DecidableEq O] [Nonempty S] [Nonempty O] in
theorem c_total_pos [Nonempty O] : 0 < ∑ o, c.c o :=
  Finset.sum_pos (fun o _ => c.c_pos o) Finset.univ_nonempty

/-- The preferences read from the counts `c`: each count divided by the
total, the same at every step. -/
noncomputable def preference : Preference O :=
  Preference.constant (fun o => c.c o / ∑ o', c.c o')
    (fun o => div_nonneg (c.c_pos o).le c.c_total_pos.le)

omit [Fintype S] [DecidableEq S] [DecidableEq O] [Nonempty S] in
/-- The preferences read from counts are a distribution at every step (book
eq. 4.10). -/
theorem preference_isCanonical : c.preference.IsCanonical := by
  intro τ
  simp only [preference, Preference.constant_mass]
  rw [← Finset.sum_div]
  exact div_self c.c_total_pos.ne'

/-- The trial these counts give, with prior temperature `β`. Every turn of
the trial reads this one model and these preferences. -/
noncomputable def trial (β : PolicyTemperature) (hT : 0 < T) : Trial S O U T :=
  ⟨⟨c.model, c.preference, c.e⟩, β, hT⟩

end Concentrations

/-! ## A run of a trial -/

/-- A run of a trial: the observations the world supplied, and a result of
each of the `T` turns. -/
structure TrialRun [Fintype U] [DecidableEq U] {T : ℕ} (x : Trial S O U T) where
  obs : ℕ → O
  out : Fin T → TurnOutput U
  yields : ∀ t : Fin T, x.Yields obs t.val t.isLt (out t)

namespace TrialRun

variable [Fintype U] [DecidableEq U] {T : ℕ} {x : Trial S O U T} (r : TrialRun x)

/-- The posterior over policies at the last step, after the observation that
follows the last action. `G` is 0 there, so it is `σ(ln E − F)` whatever the
temperature; the prior temperature is used. -/
noncomputable def finalPosterior (π : Policy U T) : ℝ :=
  (x.policyPosterior r.obs x.betaPrior T π).toReal

theorem finalPosterior_nonneg (π : Policy U T) : 0 ≤ r.finalPosterior π :=
  ENNReal.toReal_nonneg

/-- The mass the belief under `π` about step `τ` gives state `s`, once every
observation of the trial has been read (the smoothed belief,
`Trial.smoothedBelief`; the reference's `x(:,τ,π)` at the end of the trial,
`spm_MDP_VB_X.m:853–857`). 0 where `π` has been ruled out. -/
noncomputable def beliefMass (π : Policy U T) (τ : ℕ) (s : S) : ℝ :=
  match x.smoothedBelief r.obs π τ (T - τ) with
  | some b => b.p s
  | none => 0

theorem beliefMass_nonneg (π : Policy U T) (τ : ℕ) (s : S) :
    0 ≤ r.beliefMass π τ s := by
  unfold beliefMass
  cases x.smoothedBelief r.obs π τ (T - τ) with
  | some b => exact b.nonneg s
  | none => exact le_rfl

/-- The posterior over policies at step `t`, at the temperature that turn
settled at; at the last step it is `finalPosterior` (the reference's
`u(:,t)`). -/
noncomputable def posteriorAt (t : ℕ) (π : Policy U T) : ℝ :=
  if h : t < T then (x.policyPosterior r.obs (r.out ⟨t, h⟩).temperature t π).toReal
  else r.finalPosterior π

theorem posteriorAt_nonneg (t : ℕ) (π : Policy U T) : 0 ≤ r.posteriorAt t π := by
  unfold posteriorAt
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact r.finalPosterior_nonneg π

/-- The state estimate about step `τ` at the end of the trial: the smoothed
beliefs under each policy, averaged by the final posterior (Da Costa et al.
2020 eq. 12; the reference's `X(:,τ)`). -/
noncomputable def stateEstimate (τ : ℕ) (s : S) : ℝ :=
  ∑ π : Policy U T, r.finalPosterior π * r.beliefMass π τ s

theorem stateEstimate_nonneg (τ : ℕ) (s : S) : 0 ≤ r.stateEstimate τ s :=
  Finset.sum_nonneg fun π _ =>
    mul_nonneg (r.finalPosterior_nonneg π) (r.beliefMass_nonneg π τ s)

/-- The observation at step `τ` as a vector: 1 at the observed outcome. -/
def observed (τ : ℕ) (o : O) : ℝ := if o = r.obs τ then 1 else 0

theorem observed_nonneg (τ : ℕ) (o : O) : 0 ≤ r.observed τ o := by
  unfold observed; split_ifs <;> norm_num

/-- The trial as the census's learning carrier reads it: one pair
(observation vector scaled by the learning rate `η`, state estimate) per
step. -/
noncomputable def pairs (η : ℝ) : DirichletLearning.Trial O S :=
  List.ofFn fun τ : Fin (T + 1) =>
    ((fun o => η * r.observed τ.val o), r.stateEstimate τ.val)

theorem pairs_nonneg (η : ℝ) (hη : 0 ≤ η) : DirichletLearning.TrialNonneg (r.pairs η) := by
  intro p hp
  obtain ⟨τ, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨fun o => mul_nonneg hη (r.observed_nonneg τ.val o), r.stateEstimate_nonneg τ.val⟩

/-- The count a run adds to the move `s → s'` under action `u`
(Da Costa et al. 2020 eq. 32). Each policy's pair of smoothed beliefs is
weighted by that policy's posterior at the later step, as in the reference
(`db = u(k,t)·x(:,t,k)·x(:,t−1,k)'`, `spm_MDP_VB_X.m:1133–1139`). -/
noncomputable def transitionCount (u : U) (s s' : S) : ℝ :=
  ∑ τ ∈ Finset.range T, ∑ π : Policy U T,
    if x.actionAt π τ = u then
      r.posteriorAt (τ + 1) π * (r.beliefMass π (τ + 1) s' * r.beliefMass π τ s)
    else 0

theorem transitionCount_nonneg (u : U) (s s' : S) : 0 ≤ r.transitionCount u s s' :=
  Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun π _ => by
    split_ifs
    · exact mul_nonneg (r.posteriorAt_nonneg (τ + 1) π)
        (mul_nonneg (r.beliefMass_nonneg π (τ + 1) s') (r.beliefMass_nonneg π τ s))
    · exact le_rfl

end TrialRun

/-! ## Learning: from one trial to the next -/

namespace Concentrations

variable [Fintype U] [DecidableEq U] {T : ℕ} [Nonempty S] [Nonempty O]
  (c : Concentrations S O U T) (β : PolicyTemperature) (hT : 0 < T)

/-- **Learning at the end of a trial**: the counts for the next trial, with
learning rate `η` (the reference's `eta`, `spm_MDP_VB_X.m:1112–1175`). The
initial-state counts take no `η` there (`:1167`), and none here. -/
noncomputable def learnFrom {x : Trial S O U T} (η : ℝ) (hη : 0 ≤ η) (r : TrialRun x) :
    Concentrations S O U T where
  a := DirichletLearning.accumulate c.a (r.pairs η) (r.pairs_nonneg η hη)
  b := fun u s s' => c.b u s s' + η * r.transitionCount u s s'
  b_pos := fun u s s' => add_pos_of_pos_of_nonneg (c.b_pos u s s')
    (mul_nonneg hη (r.transitionCount_nonneg u s s'))
  c := fun o => c.c o + η * ∑ τ ∈ Finset.range (T + 1), r.observed τ o
  c_pos := fun o => add_pos_of_pos_of_nonneg (c.c_pos o)
    (mul_nonneg hη (Finset.sum_nonneg fun τ _ => r.observed_nonneg τ o))
  d := initialPriorLearning c.d (r.stateEstimate 0)
  d_pos := fun s => add_pos_of_pos_of_nonneg (c.d_pos s) (r.stateEstimate_nonneg 0 s)
  e := c.e.accumulate (fun π => η * r.finalPosterior π)
    (fun π => mul_nonneg hη (r.finalPosterior_nonneg π))

/-- Learning from a run of the trial these counts give. `learnFrom` is the
same step for a run of any trial with these types, which is what a linked
lower level needs: its trial is the counts' trial with the initial prior
supplied from above. -/
noncomputable def learn (η : ℝ) (hη : 0 ≤ η) (r : TrialRun (c.trial β hT)) :
    Concentrations S O U T :=
  c.learnFrom η hη r

variable (η : ℝ) (hη : 0 ≤ η) (r : TrialRun (c.trial β hT))

theorem learn_a :
    (c.learn β hT η hη r).a =
      DirichletLearning.accumulate c.a (r.pairs η) (r.pairs_nonneg η hη) := rfl

theorem learn_d (s : S) :
    (c.learn β hT η hη r).d s = c.d s + r.stateEstimate 0 s := rfl

theorem learn_e (π : Policy U T) :
    (c.learn β hT η hη r).e.weight π = c.e.weight π + η * r.finalPosterior π := rfl

/-- No likelihood count decreases. -/
theorem le_learn_a (o : O) (s : S) : c.a.conc o s ≤ (c.learn β hT η hη r).a.conc o s := by
  rw [learn_a, DirichletLearning.accumulate_conc]
  refine le_add_of_nonneg_right (List.sum_nonneg fun y hy => ?_)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  exact mul_nonneg ((r.pairs_nonneg η hη p hp).1 o) ((r.pairs_nonneg η hη p hp).2 s)

/-- No transition count decreases. -/
theorem le_learn_b (u : U) (s s' : S) : c.b u s s' ≤ (c.learn β hT η hη r).b u s s' :=
  le_add_of_nonneg_right (mul_nonneg hη (r.transitionCount_nonneg u s s'))

/-- No initial-state count decreases. -/
theorem le_learn_d (s : S) : c.d s ≤ (c.learn β hT η hη r).d s :=
  le_add_of_nonneg_right (r.stateEstimate_nonneg 0 s)

/-- No habit weight decreases. -/
theorem le_learn_e (π : Policy U T) :
    c.e.weight π ≤ (c.learn β hT η hη r).e.weight π :=
  le_add_of_nonneg_right (mul_nonneg hη (r.finalPosterior_nonneg π))

/-- No preference count decreases. -/
theorem le_learn_c (o : O) : c.c o ≤ (c.learn β hT η hη r).c o :=
  le_add_of_nonneg_right
    (mul_nonneg hη (Finset.sum_nonneg fun τ _ => r.observed_nonneg τ o))

/-- A trial of `T` actions adds exactly `η·(T + 1)` to the total of the
preference counts: `η` per observation (`dc*eta`, `spm_MDP_VB_X.m:1146–1157`;
the reference's mask `c > 0` removes nothing here, every count being
positive). -/
theorem learn_c_total :
    ∑ o, (c.learn β hT η hη r).c o = (∑ o, c.c o) + η * (T + 1) := by
  have h1 : ∀ τ : ℕ, ∑ o, r.observed τ o = 1 := fun τ => by simp [TrialRun.observed]
  simp only [learn, learnFrom, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [h1]

/-- The next trial starts from the same prior temperature. -/
theorem learn_trial_betaPrior :
    ((c.learn β hT η hη r).trial β hT).betaPrior = (c.trial β hT).betaPrior := rfl

end Concentrations

end DarkTower.AIF
