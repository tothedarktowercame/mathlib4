import DarkTower.AIF.SelectThenAct

/-!
# How two levels are linked in the literature, and how `SelectThenAct` relates

`SelectThenAct` joins two levels by letting the outer *action* pick the inner
process, and by reading the inner run as one hard outer observation. This
module states the form the literature gives, and the sense in which
`SelectThenAct` is a case of it.

## The sources

* Da Costa et al. 2020, Appendix A.4 (`refs/dacosta2020.txt:1287–1301`): a
  deep temporal model is a POMDP "at the higher level where each outcome is
  replaced by a POMDP at the lower level"; "a state at the higher level
  corresponds to a trial of observation epochs at the lower level"; "one
  computes free energy at the lower level by conditioning the probability
  distributions from Bayes rule by the variables from the higher levels ...
  Then, one computes the variational free energy at the higher levels by
  treating the lower levels as outcomes."
* Friston, Rosch, Parr, Price & Bowman, "Deep temporal models and active
  inference", Neurosci. Biobehav. Rev. 77 (2017) 388–402; the copy read is
  its republication, vol. 90 (2018) 486–501
  (`refs/friston2017deep.txt`, and the 2017 PDF `refs/friston2017deep.pdf`,
  both supplied by Joe 2026-12-13). The update equations of its Fig. 2 were
  read by eye from the PDF: 1.a state prediction error with forward and
  backward terms, 1.b outcome prediction error
  `ln o − ln C_τ·s^(i+1) + H·s`, 1.c `F_π = Σ_τ ε·s`, 1.d `G_π = Σ_τ ς·o`,
  2.a `v̇ = ε − ln D^(i−1)·s(τ)₁^(i−1)`, 2.c `π = σ(−F − G)`, 2.d the model
  average, 3 action by the most posterior mass. The display equations of its
  appendix (A.1–A.9) are missing from the 2017 PDF, which is what the 2018
  republication corrects, and could not be recovered from the saved 2018
  page; they have not been read:
  - "Hierarchical levels are linked by D ... instead of mapping from hidden
    states to outcomes they map from hidden states at the given level to the
    initial states ... at the level below" (section 2.1); "For the first
    hidden state, the prediction from the previous state is replaced by the
    prediction from the hierarchical level above" (Appendix 1). The paper's
    `D` is `link` after `A` here.
  - "These Bayesian model averages then provide (top-down) prior
    constraints on the initial states of the level below" (section 3).
  - "the sequence of posterior expectations following convergence at one
    level can be passed as (probabilistic) outcomes to the next" (section
    4); "the only sufficient statistics that are exchanged between levels
    are the Bayesian model averages of expected states" (section 3.1).
  - Table 2: `C` is the "prior probability of the m-th outcome at the i-th
    level conditioned on the n-th (hierarchical) context"; "hidden states
    can influence the expected free energy (through C matrices)" (section
    2.1).
* The reference implementation, `spm_MDP_VB_X.m` (SPM, `toolbox/DEM`), read
  by claude-15 and independently by claude-11 on 2026-12-13:
  - at upper step `t` the predicted upper outcome is `O = A·x`, a
    distribution over upper outcomes (`:589`);
  - **descending**: the lower level's prior over its initial state is
    `D = link·O` (`:590`). Optionally its preferences are `ln(linkC·O)`
    (`:625`) and its habit is `linkE·O` (`:638`);
  - the lower level then runs a whole trial (`:647`);
  - **ascending**: the upper outcome is replaced by `O = linkᵀ·X₁`, the lower
    level's belief about its first step after all of its trial's
    observations (`:655`; a smoothed belief, backward messages at
    `:853–857`). It is a non-negative vector, not a sampled outcome, and it
    is not normalised there; it is a distribution when the link is a
    bijection;
  - the code reads what is passed up through `L(s) = Σ_o A(o|s)·O(o)`
    (`:768–771`). This is the code's form and is **not** what is stated: the
    paper's Fig. 2 eq. 2.a is followed (`SoftPerception`, `Link.kernel`);
  - this happens at every upper step `t = 1 … T` (`:445`), the first
    included, and the upper level acts only `if t < T` (`:1038`);
  - the lower structure at step `t` is `spm_MDP_update(MDP.MDP(t),
    mdp(t-1))` (`:563–568`). `spm_MDP_update` is a local function of the
    same file (`:1435–1458`): it "moves Dirichlet parameters from OUT to
    MDP", the counts `a, b, c, d, e`, and nothing else. So the lower trial
    at one upper step starts from the counts its trial at the step before
    ended with.
  Nothing in the reference lets the upper *action* set up the lower level
  directly: the action enters through `B`, in forming the state belief `x`.

## What is stated

* A **link** (`Link`): for each upper outcome, a distribution over the lower
  level's initial states. Descending (`Link.descend`) is `link·O`; ascending
  (`Link.ascend`) is `linkᵀ·X`. A descended distribution is a distribution
  (`descend_nonneg`, `descend_sum`). The two are adjoint
  (`ascend_dot_descend`): the upper level's agreement between what came back
  and what it predicted equals the lower level's agreement between its
  posterior and the prior it was handed.
* **What the upper level supplies** (`Trial.withInitial`, `Link.lowerTrial`):
  the lower trial is one fixed trial with its prior over the initial state
  replaced by `link·O`. Its `A`, `B`, preferences, habit and temperature are
  untouched (`withInitial_A`, `withInitial_B`, `withInitial_C`,
  `withInitial_E`). Joe, 2026-12-13: "the selected task becomes *data* for
  the inner process"; in the reference that data is this prior.
* **The habit handed down** (`HabitLink`, `Trial.withHabit`): the lower
  level's prior over its policies set from the upper outcome, `E = linkE·O`
  (`:638`). Parr et al. 2022 (`refs/parr2022.txt:4855–4858`): "the expected
  observations under high-level states are used to form empirical priors (E)
  that influence policy selection independently of the expected free
  energy"; and (`:7553–7555`, `:7566–7567`) the higher level's outcomes
  "form empirical priors for the lower level", "we start with an empirical
  prior (D) based on the higher level".
* **Carrying lower learning** (`Link.lowerTrialFrom`, `Link.carry`): the
  lower trial at an upper step is the trial of the lower counts as they
  stand, started from `link·O`; the counts for the next upper step are
  those counts after learning from its run (`Concentrations.learnFrom`).
* **The preferences handed down** (`PreferenceLink`, `Trial.withPreference`):
  the lower level's preferences at each of its steps set from the upper
  outcome, `C = linkC·O` (`:625`; Friston et al. 2017, deep temporal models,
  Table 2).
* Soft evidence (`softLikelihood`, `softUpdate`) is in `SoftPerception`.
  Here: if what is passed up is certain of one outcome, the upper update is
  the hard update on it (`softUpdate_ascend_point`).
* **`SelectThenAct` as a case** (`Link.toSelectThenAct`): when each action
  brings about one upper outcome for certain (`brings`), and what comes back
  is read as one outcome (`witness`), the linked levels are a
  `SelectThenAct` whose inner process for action `u` is the lower trial
  started from `link (brings u)` (`toSelectThenAct_inner_q₀`).

## What this module does not claim

Reviewed by claude-11, 2026-12-13 (whistle r5,
`~/storage/c15/whistle-2026-12-13/r5.md`); the first five lines below are
from that review.

* What is passed up, the lower level's smoothed estimate of its first
  state, is produced in `TrialLearning` (`TrialRun.stateEstimate 0`) and
  used in `DeepTrial`; this module only states the maps.
* `ascend` does not give a distribution in general: the columns of a link
  sum to 1 over lower states, its rows need not.
* In the reference a link column is used as a 0/1 map (`find(ps)`,
  `:604–611`). `Link` allows any distribution in a column, which is wider.
* One state factor and one outcome modality only. The reference links per
  pair of factor and modality (`:580–581`) and multiplies the likelihood
  over modalities (`:768–771`).
* `PreferenceLink` and `HabitLink` are written over the upper level's
  predicted *outcome*, as the reference code has them. The paper conditions
  on the upper *state* (Fig. 2 eq. 1.b, `C_τ·s^(i+1)`); the two are the same
  thing with the paper's map taken as the code's map after `A`.
* The reweighting of what is passed up by the lower level's final policy
  posterior (`linkE`, `:678`) is not stated; only the descending habit is
  (`HabitLink`).
* The reweighting of what is passed up by the lower level's preferences
  (`linkC`, `:667`) is not stated; only the descending preferences are
  (`PreferenceLink`). An earlier version of this header said linked
  preferences were in the reference code only; Friston et al. 2017 (deep
  temporal models), Table 2, has them.
* In the reference the first upper outcome also comes from a lower trial.
  `toSelectThenAct` inherits `SelectThenAct`'s shape, where the outer
  observation at step 0 is given.
* A sequence of lower trials over the upper steps of one upper trial, each
  started from the counts the one before left, is not assembled into one
  run; `Link.carry` is the single step.
* The reference's generative process also sets the lower level's true
  initial state from the sampled upper outcome (`:594–611`). No generative
  process is stated in these modules.
* `toSelectThenAct` relates the two forms on the descending side only, and
  under two assumptions it does not prove of any model: that each action
  brings about one upper outcome for certain, and that this outcome depends
  on the action alone and not on the upper state (`brings : U₂ → O₂`). Its
  `witness` is free: nothing ties it to `Link.ascend`. The ascending side is
  covered only by `softUpdate_ascend_point`: if what is passed up is certain
  of one outcome, the upper update is the hard update on that outcome.
  claude-11 recommends restating `SelectThenAct` itself in the reference's
  form (set up from the upper state belief through `A`, a soft outcome
  passed up, a lower trial at every upper step including the first) and
  keeping the present form as a corollary. Not done.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision
open DarkTower.WarMachine.ExactBeliefTrajectory

/-! ## The link -/

/-- A link between two levels (`MDP.link`): for each upper outcome, a
distribution over the lower level's initial states. -/
structure Link (O₂ S₁ : Type*) [Fintype S₁] where
  toState : O₂ → S₁ → ℝ
  nonneg : ∀ o s, 0 ≤ toState o s
  sum_one : ∀ o, ∑ s, toState o s = 1

namespace Link

variable {O₂ S₁ : Type*} [Fintype O₂] [Fintype S₁] (L : Link O₂ S₁)

/-- Descending: the lower level's prior over its initial state, `D = link·O`
(`spm_MDP_VB_X.m:590`). -/
def descend (O : O₂ → ℝ) (s : S₁) : ℝ := ∑ o, L.toState o s * O o

/-- Ascending: the upper outcome read from the lower level's posterior over
its initial state, `O = linkᵀ·X` (`spm_MDP_VB_X.m:655`). -/
def ascend (X : S₁ → ℝ) (o : O₂) : ℝ := ∑ s, L.toState o s * X s

theorem descend_nonneg (O : O₂ → ℝ) (hO : ∀ o, 0 ≤ O o) (s : S₁) : 0 ≤ L.descend O s :=
  Finset.sum_nonneg fun o _ => mul_nonneg (L.nonneg o s) (hO o)

/-- A descended distribution is a distribution. -/
theorem descend_sum (O : O₂ → ℝ) : ∑ s, L.descend O s = ∑ o, O o := by
  unfold descend
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← Finset.sum_mul, L.sum_one, one_mul]

theorem ascend_nonneg (X : S₁ → ℝ) (hX : ∀ s, 0 ≤ X s) (o : O₂) : 0 ≤ L.ascend X o :=
  Finset.sum_nonneg fun s _ => mul_nonneg (L.nonneg o s) (hX s)

/-- A certain upper outcome hands down that outcome's own distribution. -/
theorem descend_point [DecidableEq O₂] (o : O₂) (s : S₁) :
    L.descend (fun o' => if o' = o then 1 else 0) s = L.toState o s := by
  simp [descend]

/-- A lower posterior certain of one state hands up, for each outcome, the
chance that outcome gives that state. -/
theorem ascend_point [DecidableEq S₁] (s : S₁) (o : O₂) :
    L.ascend (fun s' => if s' = s then 1 else 0) o = L.toState o s := by
  simp [ascend]

/-- Descending and ascending are adjoint: what came back, weighed against
what the upper level predicted, is the lower posterior weighed against the
prior it was handed. -/
theorem ascend_dot_descend (X : S₁ → ℝ) (O : O₂ → ℝ) :
    ∑ o, L.ascend X o * O o = ∑ s, X s * L.descend O s := by
  simp only [ascend, descend, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_
  ring

/-- **The paper's `D`**: the chance of each lower first state given the upper
state, `D(s₁|s₂) = Σ_o link(s₁|o)·A(o|s₂)` (Friston et al. 2017, deep
temporal models, section 2.1 and Table 2). -/
def kernel {S₂ : Type*} (A : S₂ → O₂ → ℝ) (s₂ : S₂) (s₁ : S₁) : ℝ :=
  ∑ o, L.toState o s₁ * A s₂ o

theorem kernel_nonneg {S₂ : Type*} (A : S₂ → O₂ → ℝ) (hA : ∀ s o, 0 ≤ A s o) (s₂ : S₂)
    (s₁ : S₁) : 0 ≤ L.kernel A s₂ s₁ :=
  Finset.sum_nonneg fun o _ => mul_nonneg (L.nonneg o s₁) (hA s₂ o)

/-- When the link sends each upper outcome to its own lower state for
certain, `D` at that state is `A` at that outcome. -/
theorem kernel_of_exact [DecidableEq O₂] [DecidableEq S₁] {S₂ : Type*} (A : S₂ → O₂ → ℝ)
    (f : O₂ → S₁) (hf : Function.Injective f)
    (hL : ∀ o s₁, L.toState o s₁ = if s₁ = f o then 1 else 0) (s₂ : S₂) (w : O₂) :
    L.kernel A s₂ (f w) = A s₂ w := by
  simp only [kernel, hL, hf.eq_iff]
  simp [eq_comm]

end Link
/-! ## What the upper level supplies to the lower trial -/

section Lower

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O] {T : ℕ}

/-- A trial with its prior over the initial state replaced. Nothing else
changes. -/
def Trial.withInitial (x : Trial S O U T) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hsum : ∑ s, q s = 1) : Trial S O U T :=
  { x with gen := { x.gen with
      model := { x.gen.model with q₀ := q, q₀_nonneg := hq, q₀_sum := hsum } } }

theorem Trial.withInitial_q₀ (x : Trial S O U T) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hsum : ∑ s, q s = 1) : (x.withInitial q hq hsum).gen.model.q₀ = q := rfl

theorem Trial.withInitial_A (x : Trial S O U T) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hsum : ∑ s, q s = 1) : (x.withInitial q hq hsum).gen.model.A = x.gen.model.A := rfl

theorem Trial.withInitial_B (x : Trial S O U T) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hsum : ∑ s, q s = 1) : (x.withInitial q hq hsum).gen.model.B = x.gen.model.B := rfl

theorem Trial.withInitial_C (x : Trial S O U T) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hsum : ∑ s, q s = 1) : (x.withInitial q hq hsum).gen.C = x.gen.C := rfl

theorem Trial.withInitial_E (x : Trial S O U T) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hsum : ∑ s, q s = 1) : (x.withInitial q hq hsum).gen.E = x.gen.E := rfl

theorem Trial.withInitial_betaPrior (x : Trial S O U T) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s)
    (hsum : ∑ s, q s = 1) : (x.withInitial q hq hsum).betaPrior = x.betaPrior := rfl

/-- **The lower trial under an upper outcome**: the fixed lower trial started
from `link·O`. -/
def Link.lowerTrial {O₂ : Type*} [Fintype O₂] (L : Link O₂ S) (x : Trial S O U T)
    (Ou : O₂ → ℝ) (hO : ∀ o, 0 ≤ Ou o) (hsum : ∑ o, Ou o = 1) : Trial S O U T :=
  x.withInitial (L.descend Ou) (L.descend_nonneg Ou hO) ((L.descend_sum Ou).trans hsum)

/-- A trial with its habit replaced. Nothing else changes. -/
def Trial.withHabit (x : Trial S O U T) (E : Habit (Policy U T)) : Trial S O U T :=
  { x with gen := { x.gen with E := E } }

theorem Trial.withHabit_E (x : Trial S O U T) (E : Habit (Policy U T)) :
    (x.withHabit E).gen.E = E := rfl

theorem Trial.withHabit_model (x : Trial S O U T) (E : Habit (Policy U T)) :
    (x.withHabit E).gen.model = x.gen.model := rfl

/-- A trial with its preferences replaced. Nothing else changes. -/
def Trial.withPreference (x : Trial S O U T) (C : Preference O) : Trial S O U T :=
  { x with gen := { x.gen with C := C } }

theorem Trial.withPreference_C (x : Trial S O U T) (C : Preference O) :
    (x.withPreference C).gen.C = C := rfl

theorem Trial.withPreference_model (x : Trial S O U T) (C : Preference O) :
    (x.withPreference C).gen.model = x.gen.model := rfl

/-- A link for the preferences (`MDP.linkC`; the paper's `C` conditioned on
the context of the level above): for each upper outcome and each lower step,
a weight on each lower outcome. -/
structure PreferenceLink (O₂ O₁ : Type*) where
  toOutcome : O₂ → ℕ → O₁ → ℝ
  nonneg : ∀ o τ o₁, 0 ≤ toOutcome o τ o₁

/-- Descending: the lower level's preferences, `C = linkC·O`
(`spm_MDP_VB_X.m:625`). -/
def PreferenceLink.descend {O₂ O₁ : Type*} [Fintype O₂] (L : PreferenceLink O₂ O₁)
    (Ou : O₂ → ℝ) (hO : ∀ o, 0 ≤ Ou o) : Preference O₁ where
  mass := fun τ o₁ => ∑ o, L.toOutcome o τ o₁ * Ou o
  nonneg := fun τ o₁ => Finset.sum_nonneg fun o _ => mul_nonneg (L.nonneg o τ o₁) (hO o)

/-- A certain upper outcome hands down that outcome's own preferences. -/
theorem PreferenceLink.descend_point {O₂ O₁ : Type*} [Fintype O₂] [DecidableEq O₂]
    (L : PreferenceLink O₂ O₁) (o : O₂) (τ : ℕ) (o₁ : O₁) :
    (L.descend (fun o' => if o' = o then 1 else 0)
      (fun o' => by split_ifs <;> norm_num)).mass τ o₁ = L.toOutcome o τ o₁ := by
  simp [PreferenceLink.descend]

/-- A link for the habit (`MDP.linkE`): for each upper outcome, a weight on
each lower policy. -/
structure HabitLink (O₂ P : Type*) where
  toPolicy : O₂ → P → ℝ
  nonneg : ∀ o p, 0 ≤ toPolicy o p

/-- Descending: the lower level's habit, `E = linkE·O`
(`spm_MDP_VB_X.m:638`). -/
def HabitLink.descend {O₂ P : Type*} [Fintype O₂] (L : HabitLink O₂ P) (Ou : O₂ → ℝ)
    (hO : ∀ o, 0 ≤ Ou o) : Habit P where
  weight := fun p => ∑ o, L.toPolicy o p * Ou o
  nonneg := fun p => Finset.sum_nonneg fun o _ => mul_nonneg (L.nonneg o p) (hO o)

/-- A certain upper outcome hands down that outcome's own habit. -/
theorem HabitLink.descend_point {O₂ P : Type*} [Fintype O₂] [DecidableEq O₂]
    (L : HabitLink O₂ P) (o : O₂) (p : P) :
    (L.descend (fun o' => if o' = o then 1 else 0)
      (fun o' => by split_ifs <;> norm_num)).weight p = L.toPolicy o p := by
  simp [HabitLink.descend]

end Lower
/-! ## The ascending side, when it is certain -/

section AscendPoint

variable {S O : Type*} [Fintype S] [Fintype O]

/-- **The ascending side, when it is certain.** If what the lower level
passes up is certain of one upper outcome, the upper level's update on it is
the census's exact update on that outcome. -/
theorem softUpdate_ascend_point {S₁ : Type*} [Fintype S₁] [DecidableEq S] [DecidableEq O]
    (L : Link O S₁) (X : S₁ → ℝ) (A : S → O → ℝ) (B : S → S → ℝ) (o : O) (sPrev : S → ℝ)
    (hX : L.ascend X = fun o' => if o' = o then 1 else 0) :
    softUpdate A (L.ascend X) (predictedState B sPrev) = exactUpdate A B o sPrev := by
  rw [hX]
  exact softUpdate_point A B o sPrev

end AscendPoint

/-! ## `SelectThenAct` as the case of certain outcomes -/

section Case

universe u₁ u₂ u₃ u₄ u₅ u₆

variable {S₂ : Type u₁} {O₂ : Type u₂} {U₂ : Type u₃} {T₂ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  {S₁ : Type u₄} {O₁ : Type u₅} {U₁ : Type u₆} {T₁ : ℕ}
  [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]

/-- The lower trial started from the distribution of one certain upper
outcome. -/
def Link.lowerTrialAt (L : Link O₂ S₁) (x : Trial S₁ O₁ U₁ T₁) (o : O₂) :
    Trial S₁ O₁ U₁ T₁ :=
  x.withInitial (L.toState o) (L.nonneg o) (L.sum_one o)

/-- Started from a point mass, `lowerTrial` is `lowerTrialAt`: same initial
prior. -/
theorem Link.lowerTrial_point_q₀ (L : Link O₂ S₁) (x : Trial S₁ O₁ U₁ T₁) (o : O₂)
    (hO : ∀ o', 0 ≤ (fun o' => if o' = o then (1 : ℝ) else 0) o')
    (hsum : ∑ o', (fun o' => if o' = o then (1 : ℝ) else 0) o' = 1) :
    (L.lowerTrial x _ hO hsum).gen.model.q₀ = (L.lowerTrialAt x o).gen.model.q₀ := by
  funext s
  exact L.descend_point o s

/-- **Linked levels with certain outcomes are a `SelectThenAct`.** If each
outer action brings about one upper outcome for certain, the inner process
for an action is the lower trial started from that outcome's distribution,
and what comes back is read as one outcome by `witness`. -/
def Link.toSelectThenAct (L : Link O₂ S₁) (outer : Concentrations S₂ O₂ U₂ T₂)
    (outerBeta : PolicyTemperature) (hT : 0 < T₂) (x : Trial S₁ O₁ U₁ T₁)
    (brings : U₂ → O₂) (witness : U₂ → (ℕ → O₁) → O₂) :
    SelectThenAct S₂ O₂ U₂ O₁ T₂ where
  outer := outer
  outerBeta := outerBeta
  outer_pos := hT
  inner := fun u => (L.lowerTrialAt x (brings u)).toProcess
  witness := witness

/-- In that case, what the selected action supplies to the inner trial is its
prior over the initial state, and nothing else. -/
theorem Link.lowerTrialAt_q₀ (L : Link O₂ S₁) (x : Trial S₁ O₁ U₁ T₁) (o : O₂) :
    (L.lowerTrialAt x o).gen.model.q₀ = L.toState o := rfl

theorem Link.lowerTrialAt_rest (L : Link O₂ S₁) (x : Trial S₁ O₁ U₁ T₁) (o : O₂) :
    (L.lowerTrialAt x o).gen.model.A = x.gen.model.A ∧
    (L.lowerTrialAt x o).gen.model.B = x.gen.model.B ∧
    (L.lowerTrialAt x o).gen.C = x.gen.C ∧
    (L.lowerTrialAt x o).gen.E = x.gen.E ∧
    (L.lowerTrialAt x o).betaPrior = x.betaPrior :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Case

/-! ## Carrying lower learning from one upper step to the next -/

section Carry

variable {O₂ S₁ O₁ U₁ : Type*} {T₁ : ℕ} [Fintype O₂]
  [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
  [Nonempty S₁] [Nonempty O₁]

/-- The lower trial at an upper step: the trial the lower counts give, with
its prior over the initial state replaced by `link·O`. -/
noncomputable def Link.lowerTrialFrom (L : Link O₂ S₁) (c : Concentrations S₁ O₁ U₁ T₁)
    (β : PolicyTemperature) (hT : 0 < T₁) (Ou : O₂ → ℝ) (hO : ∀ o, 0 ≤ Ou o)
    (hsum : ∑ o, Ou o = 1) : Trial S₁ O₁ U₁ T₁ :=
  L.lowerTrial (c.trial β hT) Ou hO hsum

/-- **Carrying**: the lower counts for the next upper step are the present
ones after learning from this step's lower run
(`spm_MDP_update`, `spm_MDP_VB_X.m:1435–1458`). -/
noncomputable def Link.carry (L : Link O₂ S₁) (c : Concentrations S₁ O₁ U₁ T₁)
    (β : PolicyTemperature) (hT : 0 < T₁) (η : ℝ) (hη : 0 ≤ η) (Ou : O₂ → ℝ)
    (hO : ∀ o, 0 ≤ Ou o) (hsum : ∑ o, Ou o = 1)
    (r : TrialRun (L.lowerTrialFrom c β hT Ou hO hsum)) : Concentrations S₁ O₁ U₁ T₁ :=
  c.learnFrom η hη r

/-- The lower level's own initial-state counts still learn, from its smoothed
belief about its first step, although its prior for this trial came from
above. -/
theorem Link.carry_d (L : Link O₂ S₁) (c : Concentrations S₁ O₁ U₁ T₁)
    (β : PolicyTemperature) (hT : 0 < T₁) (η : ℝ) (hη : 0 ≤ η) (Ou : O₂ → ℝ)
    (hO : ∀ o, 0 ≤ Ou o) (hsum : ∑ o, Ou o = 1)
    (r : TrialRun (L.lowerTrialFrom c β hT Ou hO hsum)) (s : S₁) :
    (L.carry c β hT η hη Ou hO hsum r).d s = c.d s + r.stateEstimate 0 s := rfl

end Carry
end DarkTower.AIF
