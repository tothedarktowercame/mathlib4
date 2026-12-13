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
  `link` of that prediction with the counts it has, what it passes up is its
  smoothed estimate of its first state, the upper level reads that through
  the paper's `D` (`Link.kernel`) by the expected log likelihood
  `Σ_{s₁} X(s₁)·ln D(s₁|s₂)` (Friston et al. 2017, deep temporal models,
  Fig. 2 eq. 2.a; read by claude-15 and by claude-11 from the PDF) and takes
  its turn, and the lower counts are carried to the next upper step.
* **Upper learning** (`DeepRun.learnUpper`): at the end of the upper trial
  its counts learn from the soft outcomes it read, by the same step as any
  trial (`Concentrations.learnSoft`): `c ← c + η·Σ_t O_t`,
  `a ← a + η·Σ_t O_t ⊗ X_t`, and `b`, `d`, `e` as in `TrialLearning`
  (`spm_MDP_VB_X.m:1124`, `:1150`). With hard observations `learnSoft` is
  `learnFrom` by definition.
## How `SelectThenAct` relates

`SelectThenAct` is the shape of a `DeepRun` in which the link is one-to-one
and what is passed up is always certain of one outcome's state (then the
upper turns are `Turn`'s turns on those outcomes, `DeepRun.yields_of_certain`),
and in which the predicted outcome is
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
  not. This is in the paper's own equation (2.a uses the lower posterior),
  not only in the reference code. The paper does not discuss it.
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
* `DeepRun` is two levels. The literature allows any number ("there is no
  limit to the number of layers one can stack", `refs/dacosta2020.txt:1297`);
  `SelectThenAct` nests to any depth, in the simpler form. A `DeepRun` whose
  lower level is itself a `DeepRun` is not stated.
* **Upper perception and upper learning read what is passed up
  differently.** Perception reads the lower state estimate `X` through `D`;
  the counts of `a` and `c` take `linkᵀ·X` (`DeepRun.passedUp`), which need
  not sum to 1. Under a one-to-one link the two agree; otherwise the upper
  level learns its likelihood over outcomes its perception did not read
  directly. The paper does not say how the upper level learns from below;
  the reference does it this way (`spm_MDP_VB_X.m:1124`, `:1150`).
* `DeepRun` uses one lower structure throughout. The reference allows a
  different one at each upper step (`MDP.MDP(t)`, `:563–568`).
* The habit link, the preference link and the generative process are not
  part of `DeepRun`; `DeepLink` states the two links on their own.
* Existence of a `DeepRun` is not proved. Each turn has a result
  (`PrecisionExists`); what remains is that the predicted outcome be a
  distribution, which needs some policy not ruled out at each upper step,
  and the assembly of the run from its turns.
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

variable [Fintype U] {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
  (ξ : ℕ → Ω → ℝ) (out : Fin T → TurnOutput U)

/-- The mass the soft belief under `π` at step `t` gives state `s`; 0 where
`π` has been ruled out. -/
noncomputable def softMass (π : Policy U T) (t : ℕ) (s : S) : ℝ :=
  match x.softBeliefUnder K hK ξ π t with
  | some b => b.p s
  | none => 0

/-- The upper level's predicted state for step `t`, before reading that
step: the prior at step 0; afterwards each policy's prediction from its
belief at the step before, averaged by the posterior over policies at the
turn just taken (the paper's Fig. 2 eq. 2.d; the reference's `X`). -/
noncomputable def predictedStateAt : ℕ → S → ℝ
  | 0 => x.gen.model.q₀
  | t + 1 => fun s =>
      ∑ π : Policy U T,
        (if h : t < T then
          (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ)
            (out ⟨t, h⟩).temperature t π).toReal
         else 0) *
        ∑ s', x.gen.model.B (x.actionAt π t) s' s * x.softMass K hK ξ π t s'

/-- The predicted upper outcome for step `t`: `O = A·x`
(`spm_MDP_VB_X.m:589`). -/
noncomputable def predictedOutcomeAt (t : ℕ) (o : O) : ℝ :=
  ∑ s, x.gen.model.A s o * x.predictedStateAt K hK ξ out t s

end Predict

end Trial

/-! ## A run of two linked levels -/

/-- **A run of two linked levels**, in the literature's form. Subscript 2 is
the upper level and 1 the lower. `x₂` is the upper trial; `c₁` the lower
counts at the start; `β₁`, `η` the lower level's prior temperature and
learning rate.

The upper level reads, at each of its steps, the lower level's belief about
its first state, through the paper's `D` (`Link.kernel`): the expected log
likelihood `Σ_{s₁} X(s₁)·ln D(s₁|s₂)` of Fig. 2 eq. 2.a. -/
structure DeepRun {S₂ O₂ U₂ S₁ O₁ U₁ : Type*} {T₂ T₁ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
    [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
    [Nonempty S₁] [Nonempty O₁]
    (L : Link O₂ S₁) (x₂ : Trial S₂ O₂ U₂ T₂) (c₁ : Concentrations S₁ O₁ U₁ T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁) (η : ℝ) (hη : 0 ≤ η) where
  /-- What the lower level passed up at each upper step: its belief about its
  first state. -/
  passedState : ℕ → S₁ → ℝ
  /-- The upper level's result at each of its turns. -/
  out : Fin T₂ → TurnOutput U₂
  /-- Each upper turn is a turn on what has been passed up so far, read
  through `D`. -/
  yields : ∀ t : Fin T₂,
    x₂.SoftYields (L.kernel x₂.gen.model.A) (L.kernel_nonneg _ x₂.gen.model.A_nonneg)
      passedState t.val t.isLt (out t)
  /-- The upper level's predicted outcome at each step. -/
  predicted : ℕ → O₂ → ℝ
  predicted_nonneg : ∀ t o, 0 ≤ predicted t o
  predicted_sum : ∀ t, ∑ o, predicted t o = 1
  /-- It is `A·x` at the upper level's predicted state. -/
  predicted_eq : ∀ t, t ≤ T₂ → ∀ o,
    predicted t o = x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
      (L.kernel_nonneg _ x₂.gen.model.A_nonneg) passedState out t o
  /-- The lower counts at each upper step. -/
  lower : ℕ → Concentrations S₁ O₁ U₁ T₁
  lower_zero : lower 0 = c₁
  /-- The lower trial's run at each upper step, the first included: the trial
  of the lower counts as they stand, started from `link` of the prediction. -/
  run : ∀ t : Fin (T₂ + 1),
    TrialRun (L.lowerTrialFrom (lower t.val) β₁ hT₁ (predicted t.val)
      (predicted_nonneg t.val) (predicted_sum t.val))
  /-- What is passed up is the lower level's smoothed, model-averaged
  estimate of its first state. -/
  ascended : ∀ t : Fin (T₂ + 1), passedState t.val = (run t).stateEstimate 0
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

/-- What is passed up, as a weighting over the upper level's outcomes:
`linkᵀ·X` (`spm_MDP_VB_X.m:655`). The upper level's counts of `a` and `c`
learn from it. -/
def passedUp (R : DeepRun L x₂ c₁ β₁ hT₁ η hη) (t : ℕ) : O₂ → ℝ :=
  L.ascend (R.passedState t)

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

/-- **When the link is one-to-one and what is passed up is always certain,
the upper turns are `Turn`'s turns.** If the link sends each upper outcome to
its own lower state for certain, and the lower level's belief about its
first state is, at every upper step, certain of the state of one outcome
`w t`, then each upper turn is a turn of `Turn` on the outcomes `w`. -/
theorem yields_of_certain (R : DeepRun L x₂ c₁ β₁ hT₁ η hη) (f : O₂ → S₁)
    (hf : Function.Injective f)
    (hL : ∀ o s₁, L.toState o s₁ = if s₁ = f o then 1 else 0) (w : ℕ → O₂)
    (hw : ∀ t s₁, R.passedState t s₁ = if s₁ = f (w t) then 1 else 0) (t : Fin T₂) :
    x₂.Yields w t.val t.isLt (R.out t) := by
  have hlik : ∀ t z, softLikelihood (L.kernel x₂.gen.model.A) (R.passedState t) z =
      softLikelihood x₂.gen.model.A (pointStream w t) z := by
    intro t z
    have h1 : R.passedState t = fun s₁ => if s₁ = f (w t) then 1 else 0 := funext (hw t)
    rw [h1, softLikelihood_point, L.kernel_of_exact _ f hf hL]
    exact (softLikelihood_point x₂.gen.model.A (w t) z).symm
  have h := (x₂.softYields_congr _ (L.kernel_nonneg _ x₂.gen.model.A_nonneg) R.passedState
    x₂.gen.model.A x₂.gen.model.A_nonneg (pointStream w) hlik t.val t.isLt (R.out t)).mp
    (R.yields t)
  exact (x₂.softYields_point w t.val t.isLt (R.out t)).mp h

/-- **Upper learning**: the upper counts after the upper trial. Its beliefs
come from what was passed up, read through `D`; its counts of `a` and `c`
come from `linkᵀ·X`. -/
noncomputable def learnUpper [Nonempty S₂] [Nonempty O₂]
    (R : DeepRun L x₂ c₁ β₁ hT₁ η hη) (hX : ∀ t s₁, 0 ≤ R.passedState t s₁)
    (c₂ : Concentrations S₂ O₂ U₂ T₂) (η₂ : ℝ) (hη₂ : 0 ≤ η₂) :
    Concentrations S₂ O₂ U₂ T₂ :=
  c₂.learnSoft x₂ η₂ hη₂ (L.kernel x₂.gen.model.A) (L.kernel_nonneg _ x₂.gen.model.A_nonneg)
    R.passedState R.passedUp (fun t o => L.ascend_nonneg _ (hX t) o)

/-- What is passed up is not negative: it is a state estimate of a lower run. -/
theorem passedState_nonneg (R : DeepRun L x₂ c₁ β₁ hT₁ η hη) (t : Fin (T₂ + 1)) (s₁ : S₁) :
    0 ≤ R.passedState t.val s₁ := by
  rw [R.ascended t]
  exact (R.run t).stateEstimate_nonneg 0 s₁

end DeepRun

end DarkTower.AIF
