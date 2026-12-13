import DarkTower.AIF.DeepLink

/-!
# Two levels joined as in the literature: a trial that reads what is passed up

`DeepLink` states the link between two levels. This module states the upper
trial that reads soft outcomes, and a run of two linked levels.

## The sources

As in `DeepLink`: Da Costa et al. 2020, Appendix A.4
(`refs/dacosta2020.txt:1287–1301`); Parr et al. 2022
(`refs/parr2022.txt:7550–7567`); and the reference implementation
`spm_MDP_VB_X.m`: predicted outcome `O = A·x` and lower prior `D = link·O`
(`:589–590`), a whole lower trial (`:647`), `O = linkᵀ·X₁` passed up
(`:655`), at every upper step from the first (`:445`), with the lower counts carried between lower
trials (`:563–568`, `:1435–1458`).

## What is stated

* Soft perception and the turn from any perception are in
  `SoftPerception`. On a stream of point masses they are exactly `Turn`'s
  (`Trial.softYields_point`).
* **A run of two linked levels** (`DeepRun`): at every upper step, the first
  included, the upper level predicts its outcome from its beliefs
  (`Trial.predictedOutcomeAt`), the lower level runs a trial started from
  `link` of that prediction with the counts it has, what it passes up is
  `linkᵀ` of its smoothed estimate of its first state, the upper level reads
  that as a soft outcome and takes its turn, and the lower counts are
  carried to the next upper step.
* **Upper learning** (`DeepRun.learnUpper`): at the end of the upper trial
  its counts learn from the soft outcomes it read, by the same step as any
  trial (`Concentrations.learnSoft`): `c ← c + η·Σ_t O_t`,
  `a ← a + η·Σ_t O_t ⊗ X_t`, and `b`, `d`, `e` as in `TrialLearning`
  (`spm_MDP_VB_X.m:1124`, `:1150`). With hard observations `learnSoft` is
  `learnFrom` by definition.
## How `SelectThenAct` relates

`SelectThenAct` is the shape of a `DeepRun` in which what is passed up is
always certain of one outcome (then the upper turns are `Turn`'s turns on
those outcomes, by `softYields_point`), and in which the predicted outcome is
certain and depends only on the last action (then the lower trial is set up
by the action, `Link.toSelectThenAct`). Neither condition is proved of any
model, and no map from `DeepRun` to `NestedRun` is constructed. The
reference's form is `DeepRun`; `SelectThenAct` stays as the simpler picture.

## What this module does not claim

* **What is passed up is the lower level's posterior, as the literature
  states.** Friston et al. 2017 (deep temporal models,
  `refs/friston2017deep.txt`, section 4): "the sequence of posterior
  expectations following convergence at one level can be passed as
  (probabilistic) outcomes to the next, while the outcomes from the highest
  level enter as prior constraints on the initial states of the level
  below"; and section 3.1: "the only sufficient statistics that are
  exchanged between levels are the Bayesian model averages of expected
  states". The paper presents this as its *asynchronous* schedule, chosen
  for "computational simplicity" over a synchronous one in which "second
  level expectations [are] informed by first level expectations as they
  accumulate evidence". An observation of claude-15's, confirmed by
  claude-11's algebra (whistle r7): the posterior passed up contains the
  prior that was handed down, so the upper level's own prediction enters
  its update twice; a message carrying only the lower *likelihood* would
  not. The paper does not discuss this.
* The lower trial has a fixed number of steps. In the paper "a sequence of
  actions terminates when the uncertainty about states prescribed by higher
  levels" falls below a threshold (section 2.2).
* In the paper's simulations "prior preferences or goals are usually
  restricted to the highest levels of a hierarchy", so the lower level is
  "purely uncertainty reducing" (section 2.2). Nothing here requires or
  forbids that.
* The upper level's predicted state for the next step averages each policy's
  prediction by the posterior at the turn just taken. It does not condition
  on the action actually taken. The reference's `X` is the same average.
* Because the prediction is contained in what is passed up, it is also
  contained in what the upper level learns `a` and `c` from
  (`learnUpper`). The same note applies.
* The upper level's per-policy prediction for the next step is the exact
  one step `B·belief`. The reference's comes out of its mean-field loop and
  includes backward terms from further predicted steps (`:470–485`,
  `:990–993`; claude-11).
* **The lower level's prior is set by the average over policies, not by the
  action selected.** An action changes what is handed down only through the
  posterior mass of the policies that take it. This is the reference's form
  (`xq = X(:,t)`, `:484`, `:589`); it differs from `SelectThenAct`, where
  the selected action sets up the inner process.
* What is passed up, `linkᵀ·X`, need not sum to 1, and it is read through
  the paper's expected log likelihood; see `SoftPerception` for why a
  stream that is not normalised is then not what the paper intends.
* `DeepRun` uses one lower structure throughout. The reference allows a
  different one at each upper step (`MDP.MDP(t)`, `:563–568`).
* The habit link, the preference link and the generative process are not
  part of `DeepRun`; `DeepLink` states the two links on their own.
* Existence of a `DeepRun` is not proved. It needs a settled precision at
  each upper and lower turn (see `Turn`) and the predicted outcome to be a
  distribution, which needs some policy not ruled out.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

namespace Trial

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (x : Trial S O U T)

/-! ## What the upper level predicts for its next step -/

section Predict

variable [Fintype U] (ℓ : ℕ → O → ℝ) (hℓ : ∀ t o, 0 ≤ ℓ t o)
  (out : Fin T → TurnOutput U)

/-- The mass the soft belief under `π` at step `t` gives state `s`; 0 where
`π` has been ruled out. -/
noncomputable def softMass (π : Policy U T) (t : ℕ) (s : S) : ℝ :=
  match x.softBeliefUnder ℓ hℓ π t with
  | some b => b.p s
  | none => 0

/-- The upper level's predicted state for step `t`, before reading that
step: the prior at step 0; afterwards each policy's prediction from its
belief at the step before, averaged by the posterior over policies at the
turn just taken (the reference's `X`). -/
noncomputable def predictedStateAt : ℕ → S → ℝ
  | 0 => x.gen.model.q₀
  | t + 1 => fun s =>
      ∑ π : Policy U T,
        (if h : t < T then
          (x.posteriorFrom (x.softBeliefUnder ℓ hℓ) (x.softFreeEnergy ℓ hℓ)
            (out ⟨t, h⟩).temperature t π).toReal
         else 0) *
        ∑ s', x.gen.model.B (x.actionAt π t) s' s * x.softMass ℓ hℓ π t s'

/-- The predicted upper outcome for step `t`: `O = A·x`
(`spm_MDP_VB_X.m:589`). -/
noncomputable def predictedOutcomeAt (t : ℕ) (o : O) : ℝ :=
  ∑ s, x.gen.model.A s o * x.predictedStateAt ℓ hℓ out t s

end Predict

end Trial

/-! ## A run of two linked levels -/

/-- **A run of two linked levels**, in the reference's form. Subscript 2 is
the upper level and 1 the lower. `x₂` is the upper trial; `c₁` the lower
counts at the start; `β₁`, `η` the lower level's prior temperature and
learning rate. -/
structure DeepRun {S₂ O₂ U₂ S₁ O₁ U₁ : Type*} {T₂ T₁ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
    [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
    [Nonempty S₁] [Nonempty O₁]
    (L : Link O₂ S₁) (x₂ : Trial S₂ O₂ U₂ T₂) (c₁ : Concentrations S₁ O₁ U₁ T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁) (η : ℝ) (hη : 0 ≤ η) where
  /-- What the lower level passed up at each upper step. -/
  passedUp : ℕ → O₂ → ℝ
  passedUp_nonneg : ∀ t o, 0 ≤ passedUp t o
  /-- The upper level's result at each of its turns. -/
  out : Fin T₂ → TurnOutput U₂
  /-- Each upper turn is a turn on the soft outcomes read so far. -/
  yields : ∀ t : Fin T₂, x₂.SoftYields passedUp passedUp_nonneg t.val t.isLt (out t)
  /-- The upper level's predicted outcome at each step. -/
  predicted : ℕ → O₂ → ℝ
  predicted_nonneg : ∀ t o, 0 ≤ predicted t o
  predicted_sum : ∀ t, ∑ o, predicted t o = 1
  /-- It is `A·x` at the upper level's predicted state. -/
  predicted_eq : ∀ t, t ≤ T₂ → ∀ o,
    predicted t o = x₂.predictedOutcomeAt passedUp passedUp_nonneg out t o
  /-- The lower counts at each upper step. -/
  lower : ℕ → Concentrations S₁ O₁ U₁ T₁
  lower_zero : lower 0 = c₁
  /-- The lower trial's run at each upper step, the first included: the trial
  of the lower counts as they stand, started from `link` of the prediction. -/
  run : ∀ t : Fin (T₂ + 1),
    TrialRun (L.lowerTrialFrom (lower t.val) β₁ hT₁ (predicted t.val)
      (predicted_nonneg t.val) (predicted_sum t.val))
  /-- What is passed up is `linkᵀ` of the lower level's smoothed estimate of
  its first state. -/
  ascended : ∀ t : Fin (T₂ + 1),
    passedUp t.val = L.ascend ((run t).stateEstimate 0)
  /-- The lower counts are carried to the next upper step. -/
  carried : ∀ t : Fin (T₂ + 1),
    lower (t.val + 1) = L.carry (lower t.val) β₁ hT₁ η hη (predicted t.val)
      (predicted_nonneg t.val) (predicted_sum t.val) (run t)

namespace DeepRun

variable {S₂ O₂ U₂ S₁ O₁ U₁ : Type*} {T₂ T₁ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
  [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
  [Nonempty S₁] [Nonempty O₁]
  {L : Link O₂ S₁} {x₂ : Trial S₂ O₂ U₂ T₂} {c₁ : Concentrations S₁ O₁ U₁ T₁}
  {β₁ : PolicyTemperature} {hT₁ : 0 < T₁} {η : ℝ} {hη : 0 ≤ η}

/-- **What the upper level hands down is the lower trial's prior over its
first state, and nothing else of its forward model.** -/
theorem lower_initial (R : DeepRun L x₂ c₁ β₁ hT₁ η hη) (t : ℕ) :
    (L.lowerTrialFrom (R.lower t) β₁ hT₁ (R.predicted t) (R.predicted_nonneg t)
      (R.predicted_sum t)).gen.model.q₀ = L.descend (R.predicted t) := rfl

/-- The first upper step has a lower trial like every other, started from the
upper level's prior: its prediction is `A·D`. -/
theorem predicted_zero (R : DeepRun L x₂ c₁ β₁ hT₁ η hη) (o : O₂) :
    R.predicted 0 o = ∑ s, x₂.gen.model.A s o * x₂.gen.model.q₀ s :=
  R.predicted_eq 0 (Nat.zero_le _) o

/-- **When what is passed up is always certain, the upper turns are `Turn`'s
turns** on those outcomes. -/
theorem yields_of_certain (R : DeepRun L x₂ c₁ β₁ hT₁ η hη) (w : ℕ → O₂)
    (hw : R.passedUp = pointStream w) (t : Fin T₂) :
    x₂.Yields w t.val t.isLt (R.out t) := by
  have h := R.yields t
  have hgen : ∀ (ℓ : ℕ → O₂ → ℝ) (hℓ : ∀ t o, 0 ≤ ℓ t o), ℓ = pointStream w →
      x₂.SoftYields ℓ hℓ t.val t.isLt (R.out t) → x₂.Yields w t.val t.isLt (R.out t) := by
    intro ℓ hℓ he hy
    subst he
    exact (x₂.softYields_point w t.val t.isLt (R.out t)).mp hy
  exact hgen R.passedUp R.passedUp_nonneg hw h

/-- **Upper learning**: the upper counts after the upper trial, from the soft
outcomes it read. -/
noncomputable def learnUpper [Nonempty S₂] [Nonempty O₂]
    (R : DeepRun L x₂ c₁ β₁ hT₁ η hη) (c₂ : Concentrations S₂ O₂ U₂ T₂) (η₂ : ℝ)
    (hη₂ : 0 ≤ η₂) : Concentrations S₂ O₂ U₂ T₂ :=
  c₂.learnSoft x₂ η₂ hη₂ R.passedUp R.passedUp_nonneg

/-- The upper preference counts gain `η₂` times the total mass passed up. -/
theorem learnUpper_c_total [Nonempty S₂] [Nonempty O₂]
    (R : DeepRun L x₂ c₁ β₁ hT₁ η hη) (c₂ : Concentrations S₂ O₂ U₂ T₂) (η₂ : ℝ)
    (hη₂ : 0 ≤ η₂) :
    ∑ o, (R.learnUpper c₂ η₂ hη₂).c o =
      (∑ o, c₂.c o) + η₂ * ∑ τ ∈ Finset.range (T₂ + 1), ∑ o, R.passedUp τ o :=
  c₂.learnSoft_c_total x₂ η₂ hη₂ R.passedUp R.passedUp_nonneg

end DeepRun
end DarkTower.AIF
