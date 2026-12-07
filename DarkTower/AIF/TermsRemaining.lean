import DarkTower.AIF.Terms
import DarkTower.WarMachine.R1ThreeAxes
import DarkTower.WarMachine.SensoryPredictionError
import DarkTower.WarMachine.CascadeEFE
import DarkTower.WarMachine.CascadeSpec

/-!
# AIF term census, continued: the concepts that needed a decision

`DarkTower.AIF.Terms` is the census; `TermsCascade` and `TermsIdentified` add
entries whose carrier was already settled. The concepts here had either several
candidate carriers, or none (inventory: futon2
`holes/labs/wm-contract/R-NUMBERS-one-edition.md`, "The concept half"; candidate
tables: `G5a-1-report.md`). Each entry below states the choice and its source.

## Chosen among several candidates

* **Belief** over hidden states: a distribution on the finite state space, the
  type of `initialBelief` and of `rolloutState` in the declared formalism.
  Carrier: `R1ThreeAxes.Belief`. The channel mean/variance record
  (`Holes.BeliefState`) and the token and slow beliefs are other grains and are
  not this entry.
* **Sensory prediction error**: Buckley et al. 2017 eq. (46), order-0 reduction,
  `ε = o − g(μ)` (`refs/buckley2017.txt:1128–1134`, as cited by the carrier's
  own header). Carrier: `SensoryPredictionError.sensoryPredictionError`.
* **Channel precision** `Π`: a nonnegative weight per observation channel.
  Carrier: `Holes.PrecisionMap`. It is a different quantity from the policy
  precision `γ` (`PolicyPrecision.policyPrecision`) and from the likelihood
  precision `ζ` (`temperedLikelihood` in `Terms`).
* **Policy** `π`: Da Costa et al. 2020, notation table: "π Policy. Random
  variable over Π, or element of" (`refs/dacosta2020.txt:293`). In the declared
  formalism an element of Π is a sequence of `T` actions, the type
  `expectedFreeEnergy` already takes. The cascade-grain policy
  (`CascadeEFE.Policy`) is identified separately; no theorem here relates the
  two grains.
* **Pattern** and **cascade**: the War Machine's units of action and their
  arrangement. Carriers: `Holes.Pattern`, `CascadeSpec.Cascade`. These are the
  machine's own structures; the literature gives the policy, not the pattern.

## Defined here because no carrier existed

* **The generative model as one object**: Da Costa et al. 2020 name its
  components A, B, D (the forward model), C (preferences) and the prior over
  policies (`refs/dacosta2020.txt:316–322` for A and B; eq. (27),
  `refs/dacosta2020.txt:1209–1215`, for the factorisation with `P(π)`).
  `GenerativeModel` bundles the census carriers of those five.
* **Learning of the initial-state prior D by counts**: Da Costa et al. 2020,
  Appendix A.1, eq. (33): `d = d + s₁` (`refs/dacosta2020.txt:1260`), where
  `s₁` is the posterior over the first state. `initialPriorLearning` is that
  update. The War Machine does not use it: its click starts from a fixed belief.
* **Hierarchical (deep temporal) model**: Da Costa et al. 2020, Appendix A.4:
  "a POMDP … at the higher level where each outcome is replaced by a POMDP at
  the lower level" and "a state at the higher level corresponds to a trial of
  observation epochs at the lower level" (`refs/dacosta2020.txt:1287–1296`).
  `TwoLevelModel` states exactly that much: an upper forward model, a lower
  forward model for each upper outcome, and the length of a lower trial. Belief
  updating across the levels is not stated here.
* **Faithfulness of a quantity** (requirement R18 of futon2
  `docs/futon-aif-completeness.md`; this one is the contract's notion, not the
  literature's): an implementation agrees with its definition on stated inputs.

## Left as parameters, by decision

The hidden-state space `S`, the outcome space `O`, the action space `U` and the
realised observation are type parameters and inputs of every declaration in the
census. The formalism fixes them as finite types and says nothing more; which
states, outcomes and actions a given machine has is supplied where the machine
is described (`Proof2`), not here.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]

/-! ## Chosen among several candidates -/

/-- A belief over hidden states: a distribution on the finite state space. -/
abbrev Belief (S : Type*) [Fintype S] := R1ThreeAxes.Belief S

/-- The initial-state prior of a forward model is a belief. -/
def initialBeliefAsBelief (M : ForwardModel S O U) : Belief S :=
  ⟨M.q₀, M.q₀_nonneg, M.q₀_sum⟩

theorem initialBeliefAsBelief_p (M : ForwardModel S O U) :
    (initialBeliefAsBelief M).p = initialBelief M := rfl

/-- Sensory prediction error (Buckley et al. 2017 eq. 46, order 0), identified. -/
def sensoryPredictionError {M : Type*} (g : M → Channel → ℝ)
    (o : ObservationVector) (μ : M) : Channel → ℝ :=
  SensoryPredictionError.sensoryPredictionError g o μ

theorem sensoryPredictionError_def {M : Type*} (g : M → Channel → ℝ)
    (o : ObservationVector) (μ : M) :
    sensoryPredictionError g o μ =
      SensoryPredictionError.sensoryPredictionError g o μ := rfl

/-- Channel precision `Π`, identified. -/
abbrev ChannelPrecision := Holes.PrecisionMap

/-- A policy in the declared formalism: a sequence of `T` actions. -/
abbrev Policy (U : Type*) (T : ℕ) := Fin T → U

/-- The cascade-grain policy, identified. -/
abbrev CascadePolicy (P : Type*) := CascadeEFE.Policy P

/-- A pattern, identified. -/
abbrev Pattern (State Action : Type*) := Holes.Pattern State Action

/-- A cascade over a pattern library, identified. -/
abbrev Cascade (L : CascadeSpec.Library) := CascadeSpec.Cascade L

/-! ## Defined here -/

/-- The generative model as one object: forward model (A, B, D), preferences C
and the prior over policies E, for policies of length `T`. -/
structure GenerativeModel (S O U : Type*) [Fintype S] [DecidableEq S] [Fintype O]
    [DecidableEq O] (T : ℕ) where
  model : ForwardModel S O U
  C : Preference O
  E : Habit (Policy U T)

/-- Learning of the initial-state prior by counts (Da Costa et al. 2020,
eq. 33): add the posterior over the first state to the concentration. -/
def initialPriorLearning (d s₁ : S → ℝ) : S → ℝ := fun s => d s + s₁ s

omit [Fintype S] [DecidableEq S] in
theorem initialPriorLearning_nonneg (d s₁ : S → ℝ) (hd : ∀ s, 0 ≤ d s)
    (hs : ∀ s, 0 ≤ s₁ s) (s : S) : 0 ≤ initialPriorLearning d s₁ s :=
  add_nonneg (hd s) (hs s)

omit [DecidableEq S] in
/-- One trial adds exactly one count in total when `s₁` is a distribution. -/
theorem initialPriorLearning_sum (d s₁ : S → ℝ) (hs : ∑ s, s₁ s = 1) :
    ∑ s, initialPriorLearning d s₁ s = (∑ s, d s) + 1 := by
  simp [initialPriorLearning, Finset.sum_add_distrib, hs]

omit [Fintype S] [DecidableEq S] in
/-- No concentration decreases. -/
theorem le_initialPriorLearning (d s₁ : S → ℝ) (hs : ∀ s, 0 ≤ s₁ s) (s : S) :
    d s ≤ initialPriorLearning d s₁ s :=
  le_add_of_nonneg_right (hs s)

/-- A two-level (deep temporal) model: an upper forward model, and for each
upper outcome a lower forward model, run for a trial of `trialLength` steps
(Da Costa et al. 2020, Appendix A.4). -/
structure TwoLevelModel (S₂ O₂ U₂ S₁ O₁ U₁ : Type*) [Fintype S₂] [DecidableEq S₂]
    [Fintype O₂] [DecidableEq O₂] [Fintype S₁] [DecidableEq S₁] [Fintype O₁]
    [DecidableEq O₁] where
  upper : ForwardModel S₂ O₂ U₂
  lower : O₂ → ForwardModel S₁ O₁ U₁
  trialLength : ℕ
  trialLength_pos : 0 < trialLength

/-- The lower level's starting belief, given the upper level's outcome. -/
def TwoLevelModel.lowerInitial {S₂ O₂ U₂ S₁ O₁ U₁ : Type*} [Fintype S₂]
    [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] [Fintype S₁] [DecidableEq S₁]
    [Fintype O₁] [DecidableEq O₁] (H : TwoLevelModel S₂ O₂ U₂ S₁ O₁ U₁) (o₂ : O₂) :
    Belief S₁ :=
  initialBeliefAsBelief (H.lower o₂)

/-- An implementation is faithful to a definition on stated inputs when the two
agree on each of them (requirement R18). -/
def FaithfulOn {α β : Type*} (inputs : Finset α) (impl spec : α → β) : Prop :=
  ∀ x ∈ inputs, impl x = spec x

theorem FaithfulOn.refl {α β : Type*} (inputs : Finset α) (f : α → β) :
    FaithfulOn inputs f f := fun _ _ => rfl

/-- Faithfulness on a set of inputs holds on every subset of it. -/
theorem FaithfulOn.mono {α β : Type*} {small big : Finset α} {impl spec : α → β}
    (h : FaithfulOn big impl spec) (hsub : small ⊆ big) :
    FaithfulOn small impl spec := fun x hx => h x (hsub hx)

/-- One disagreement on a stated input refutes faithfulness. -/
theorem not_faithfulOn_of_ne {α β : Type*} {inputs : Finset α} {impl spec : α → β}
    {x : α} (hx : x ∈ inputs) (hne : impl x ≠ spec x) :
    ¬ FaithfulOn inputs impl spec := fun h => hne (h x hx)

end DarkTower.AIF
