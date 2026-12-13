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
(`:655`), read through `L(s) = Σ_o A(o|s)·O(o)` (`:768–771`), at every upper
step from the first (`:445`), with the lower counts carried between lower
trials (`:563–568`, `:1435–1458`).

## What is stated

* **A turn from any perception** (`Trial.gFrom`, `posteriorFrom`,
  `precisionErrorFrom`, `SettledFrom`, `SelectsFrom`, `YieldsFrom`): the
  second half of a turn (G, the posterior over policies, precision, action)
  as a function of the beliefs and `F` it is given. `Turn`'s turn is this at
  `beliefUnder` and `freeEnergy` (`yields_iff_yieldsFrom`, by definition).
* **Soft perception** (`softBayes`, `Trial.softBeliefUnder`,
  `Trial.softFreeEnergy`): the same recursion as `Turn`'s, reading at each
  step a non-negative vector over outcomes through `softLikelihood`.
* **A hard observation is the case of a point mass**
  (`Trial.softBeliefUnder_point`, `Trial.softFreeEnergy_point`,
  `Trial.softYields_point`): on a stream of point masses the soft beliefs,
  the soft `F` and the results of a soft turn are exactly `Turn`'s.
* **A run of two linked levels** (`DeepRun`): at every upper step, the first
  included, the upper level predicts its outcome from its beliefs
  (`Trial.predictedOutcomeAt`), the lower level runs a trial started from
  `link` of that prediction with the counts it has, what it passes up is
  `linkᵀ` of its smoothed estimate of its first state, the upper level reads
  that as a soft outcome and takes its turn, and the lower counts are
  carried to the next upper step.

## How `SelectThenAct` relates

`SelectThenAct` is the shape of a `DeepRun` in which what is passed up is
always certain of one outcome (then the upper turns are `Turn`'s turns on
those outcomes, by `softYields_point`), and in which the predicted outcome is
certain and depends only on the last action (then the lower trial is set up
by the action, `Link.toSelectThenAct`). Neither condition is proved of any
model, and no map from `DeepRun` to `NestedRun` is constructed. The
reference's form is `DeepRun`; `SelectThenAct` stays as the simpler picture.

## What this module does not claim

* **What is passed up follows the reference, not an exact derivation.** The
  reference passes up the lower level's *posterior* about its first state,
  which already contains the prior that was handed down. An exact message
  would be the *likelihood* of the lower trial's observations given each
  upper outcome. The literature's text gives no formula ("treating the lower
  levels as outcomes"), so the reference's form is what is stated. This
  observation is claude-15's and awaits review.
* The upper level's predicted state for the next step averages each policy's
  prediction by the posterior at the turn just taken. It does not condition
  on the action actually taken. The reference's `X` is the same average.
* Learning at the upper level from soft outcomes is not stated
  (`Concentrations.learnFrom` reads hard observations for `a` and `c`).
* The habit link, linked preferences and the generative process are not
  part of `DeepRun`.
* Existence of a `DeepRun` is not proved. It needs a settled precision at
  each upper and lower turn (see `Turn`) and the predicted outcome to be a
  distribution, which needs some policy not ruled out.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

/-! ## The soft update as a belief -/

section SoftBelief

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]

omit [DecidableEq S] [DecidableEq O] in
theorem softUpdate_nonneg (A : S → O → ℝ) (Ou : O → ℝ) (prior : S → ℝ)
    (hA : ∀ s o, 0 ≤ A s o) (hO : ∀ o, 0 ≤ Ou o) (hp : ∀ s, 0 ≤ prior s) {q : S → ℝ}
    (h : softUpdate A Ou prior = some q) (s : S) : 0 ≤ q s := by
  classical
  have hL : ∀ z, 0 ≤ softLikelihood A Ou z := fun z =>
    Finset.sum_nonneg fun o _ => mul_nonneg (hA z o) (hO o)
  unfold softUpdate at h
  split_ifs at h with h0
  cases h
  exact div_nonneg (mul_nonneg (hL s) (hp s))
    (Finset.sum_nonneg fun z _ => mul_nonneg (hL z) (hp z))

omit [DecidableEq S] in
theorem Belief.ext_p {a b : Belief S} (h : a.p = b.p) : a = b := by
  cases a; cases b; cases h; rfl

omit [DecidableEq S] in
theorem Belief.option_ext {a b : Option (Belief S)}
    (h : a.map (·.p) = b.map (·.p)) : a = b := by
  match a, b, h with
  | none, none, _ => rfl
  | some a, some b, h =>
    simp only [Option.map_some, Option.some.injEq] at h
    exact congrArg some (Belief.ext_p h)
  | none, some _, h => simp at h
  | some _, none, h => simp at h

/-- The update on a soft outcome, returning a `Belief`. -/
noncomputable def softBayes (M : ForwardModel S O U) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (Ou : O → ℝ) (hO : ∀ o, 0 ≤ Ou o) (s : Belief S) :
    Option (Belief S) :=
  (softUpdate M.A Ou (predictedState B s.p)).pmap
    (fun q hq => ⟨q,
      softUpdate_nonneg M.A Ou _ M.A_nonneg hO (predictedState_nonneg B s.p hB s.nonneg) hq,
      softUpdate_sum M.A Ou _ hq⟩)
    (fun _ hq => hq)

theorem softBayes_p (M : ForwardModel S O U) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (Ou : O → ℝ) (hO : ∀ o, 0 ≤ Ou o) (s : Belief S) :
    (softBayes M B hB Ou hO s).map (·.p) = softUpdate M.A Ou (predictedState B s.p) := by
  unfold softBayes
  rw [Option.map_pmap]
  simp

/-- A stream of certain outcomes. -/
def pointStream (o : ℕ → O) : ℕ → O → ℝ := fun t o' => if o' = o t then 1 else 0

omit [Fintype O] in
theorem pointStream_nonneg (o : ℕ → O) (t : ℕ) (o' : O) : 0 ≤ pointStream o t o' := by
  unfold pointStream; split_ifs <;> norm_num

/-- On a certain outcome the soft update is the census update. -/
theorem softBayes_point (M : ForwardModel S O U) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (o : ℕ → O) (t : ℕ) (s : Belief S) :
    softBayes M B hB (pointStream o t) (pointStream_nonneg o t) s =
      bayesUpdate M B hB (o t) s := by
  apply Belief.option_ext
  rw [softBayes_p, bayesUpdate_p, exactBeliefUpdate_def]
  exact softUpdate_point M.A B (o t) s.p

end SoftBelief

namespace Trial

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (x : Trial S O U T)

/-! ## A turn from any perception -/

section From

variable (bel : Policy U T → ℕ → Option (Belief S)) (F : Policy U T → ℕ → EReal)

/-- `G(π)` at step `t` from the belief given for `π`. -/
noncomputable def gFrom (π : Policy U T) (t : ℕ) : EReal :=
  match bel π t with
  | some s =>
    if ht : t < T then
      DarkTower.AIF.expectedFreeEnergy (planningModel x.gen.model s)
        (Nat.sub_pos_of_lt ht) (restOfPolicy π t) (x.gen.C.shift t)
    else 0
  | none => ⊤

variable [Fintype U]

/-- The posterior over policies `σ(ln E − F − γG)` from the given beliefs and
`F`. -/
noncomputable def posteriorFrom (β : PolicyTemperature) (t : ℕ) (π : Policy U T) : ENNReal :=
  extendedPolicyPosterior β x.gen.E (fun p => F p t) (fun p => x.gFrom bel p t) π

/-- The prior over policies `σ(ln E − γG)`. -/
noncomputable def priorFrom (β : PolicyTemperature) (t : ℕ) (π : Policy U T) : ENNReal :=
  extendedPolicyPosterior β x.gen.E (fun _ => 0) (fun p => x.gFrom bel p t) π

/-- The precision error `(β_prior − β) + (π − π₀)·G`. -/
noncomputable def precisionErrorFrom (β : PolicyTemperature) (t : ℕ) : ℝ :=
  x.betaPrior.beta - β.beta +
    ∑ π : Policy U T, ((x.posteriorFrom bel F β t π).toReal -
      (x.priorFrom bel β t π).toReal) * (x.gFrom bel π t).toReal

def SettledFrom (β : PolicyTemperature) (t : ℕ) : Prop :=
  x.precisionErrorFrom bel F β t = 0

variable [DecidableEq U]

noncomputable def actionMassFrom (β : PolicyTemperature) (t : ℕ) (ht : t < T) (u : U) :
    ENNReal :=
  ∑ π : Policy U T, if π ⟨t, ht⟩ = u then x.posteriorFrom bel F β t π else 0

def SelectsFrom (β : PolicyTemperature) (t : ℕ) (ht : t < T) (u : U) : Prop :=
  ∀ u' : U, x.actionMassFrom bel F β t ht u' ≤ x.actionMassFrom bel F β t ht u

/-- A result of turn `t` from the given beliefs and `F`. -/
def YieldsFrom (t : ℕ) (ht : t < T) (r : TurnOutput U) : Prop :=
  x.SettledFrom bel F r.temperature t ∧ x.SelectsFrom bel F r.temperature t ht r.action

end From

/-- `Turn`'s `G` is `gFrom` at `beliefUnder`. -/
theorem expectedFreeEnergy_eq_gFrom (o : ℕ → O) (π : Policy U T) (t : ℕ) :
    x.expectedFreeEnergy o π t = x.gFrom (x.beliefUnder o) π t := rfl

/-- **`Turn`'s turn is the turn from its own perception.** -/
theorem yields_iff_yieldsFrom [Fintype U] [DecidableEq U] (o : ℕ → O) (t : ℕ) (ht : t < T)
    (r : TurnOutput U) :
    x.Yields o t ht r ↔ x.YieldsFrom (x.beliefUnder o) (x.freeEnergy o) t ht r := Iff.rfl

/-! ## Soft perception -/

section SoftPerception

variable (ℓ : ℕ → O → ℝ) (hℓ : ∀ t o, 0 ≤ ℓ t o)

/-- The belief under `π` after the soft outcomes `ℓ 0 … ℓ t`. -/
noncomputable def softBeliefUnder (π : Policy U T) : ℕ → Option (Belief S)
  | 0 => softBayes x.gen.model noTransition noTransition_nonneg (ℓ 0) (hℓ 0)
      (initialBeliefAsBelief x.gen.model)
  | t + 1 => (softBeliefUnder π t).bind fun s =>
      softBayes x.gen.model (x.gen.model.B (x.actionAt π t))
        (x.gen.model.B_nonneg _) (ℓ (t + 1)) (hℓ (t + 1)) s

/-- One summand of `F(π)` on soft outcomes: the census free energy with the
likelihood `Σ_o A(o|s)·ℓ_τ(o)`. -/
noncomputable def softStepFreeEnergy (π : Policy U T) : ℕ → EReal
  | 0 =>
    match x.softBeliefUnder ℓ hℓ π 0 with
    | some s' => variationalFreeEnergy (fun z => softLikelihood x.gen.model.A (ℓ 0) z)
        (predictedState noTransition x.gen.model.q₀) s'.p
    | none => ⊤
  | t + 1 =>
    match x.softBeliefUnder ℓ hℓ π t, x.softBeliefUnder ℓ hℓ π (t + 1) with
    | some s, some s' =>
      variationalFreeEnergy (fun z => softLikelihood x.gen.model.A (ℓ (t + 1)) z)
        (predictedState (x.gen.model.B (x.actionAt π t)) s.p) s'.p
    | _, _ => ⊤

/-- `F(π)` at turn `t` on the soft outcomes `ℓ 0 … ℓ t`. -/
noncomputable def softFreeEnergy (π : Policy U T) : ℕ → EReal
  | 0 => x.softStepFreeEnergy ℓ hℓ π 0
  | t + 1 => softFreeEnergy π t + x.softStepFreeEnergy ℓ hℓ π (t + 1)

/-- A result of turn `t` on soft outcomes. -/
def SoftYields [Fintype U] [DecidableEq U] (t : ℕ) (ht : t < T) (r : TurnOutput U) : Prop :=
  x.YieldsFrom (x.softBeliefUnder ℓ hℓ) (x.softFreeEnergy ℓ hℓ) t ht r

end SoftPerception

/-! ## A hard observation is the case of a point mass -/

theorem softBeliefUnder_point (o : ℕ → O) (π : Policy U T) (t : ℕ) :
    x.softBeliefUnder (pointStream o) (pointStream_nonneg o) π t = x.beliefUnder o π t := by
  induction t with
  | zero => exact softBayes_point _ _ _ o 0 _
  | succ t ih =>
    simp only [softBeliefUnder, beliefUnder, ih]
    congr 1
    funext s
    exact softBayes_point _ _ _ o (t + 1) s

omit [DecidableEq S] in
theorem softLikelihood_pointStream (A : S → O → ℝ) (o : ℕ → O) (t : ℕ) :
    (fun z => softLikelihood A (pointStream o t) z) = fun z => A z (o t) := by
  funext z
  exact softLikelihood_point A (o t) z

theorem softStepFreeEnergy_point (o : ℕ → O) (π : Policy U T) (t : ℕ) :
    x.softStepFreeEnergy (pointStream o) (pointStream_nonneg o) π t =
      x.stepFreeEnergy o π t := by
  cases t with
  | zero =>
    simp only [softStepFreeEnergy, stepFreeEnergy, softBeliefUnder_point,
      softLikelihood_pointStream]
    cases x.beliefUnder o π 0 <;> rfl
  | succ t =>
    simp only [softStepFreeEnergy, stepFreeEnergy, softBeliefUnder_point,
      softLikelihood_pointStream]
    cases x.beliefUnder o π t <;> cases x.beliefUnder o π (t + 1) <;> rfl

theorem softFreeEnergy_point (o : ℕ → O) (π : Policy U T) (t : ℕ) :
    x.softFreeEnergy (pointStream o) (pointStream_nonneg o) π t = x.freeEnergy o π t := by
  induction t with
  | zero => exact x.softStepFreeEnergy_point o π 0
  | succ t ih =>
    simp only [softFreeEnergy, freeEnergy, ih, softStepFreeEnergy_point]

/-- **On certain outcomes a soft turn is `Turn`'s turn.** -/
theorem softYields_point [Fintype U] [DecidableEq U] (o : ℕ → O) (t : ℕ) (ht : t < T)
    (r : TurnOutput U) :
    x.SoftYields (pointStream o) (pointStream_nonneg o) t ht r ↔ x.Yields o t ht r := by
  have hb : x.softBeliefUnder (pointStream o) (pointStream_nonneg o) = x.beliefUnder o := by
    funext π t; exact x.softBeliefUnder_point o π t
  have hF : x.softFreeEnergy (pointStream o) (pointStream_nonneg o) = x.freeEnergy o := by
    funext π t; exact x.softFreeEnergy_point o π t
  unfold SoftYields
  rw [hb, hF]
  exact (x.yields_iff_yieldsFrom o t ht r).symm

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

end DeepRun

end DarkTower.AIF
