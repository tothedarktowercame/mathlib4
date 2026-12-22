import DarkTower.AIF.TermsRemaining
import DarkTower.AIF.PredictedOutcomeRelations
import DarkTower.WarMachine.TokenState
import DarkTower.WarMachine.CascadeCoApplyG
import DarkTower.WarMachine.R1ThreeAxes

/-!
# Relations among belief-state grains

Da Costa et al. 2020 define the approximate posterior in Table 2
(`refs/dacosta2020.txt:295-302`):

> Q                  Approximate posterior distribution.                 Probability distribution over the latent
> variables of the generative model.
> Cat       Categorical distribution; probability distribution over      Probability distribution over a finite set
> a finite set assigning strictly positive probabilities.      of cardinality k with parameter   space
> {x ∈ Rk |xi > 0, i xi = 1}

Buckley et al. 2017 describe the different, Laplace-encoded grain
(`refs/buckley2017.txt:303-310`):

> In Section 4 we discuss the approximations that allow the brain to explicitly
> instantiate the R-density and thus specify IFE. Specifically, we make the ap-
> proximation that the R-density take Gaussian form, the Laplace approximation,
> and that brain states, e.g. neural activity, represent the sufficient statistics of
> this distribution (mean and variance). Utilising this form for the R-density and
> various other approximations we derive an expression for the IFE in terms of the
> unknown G-density only; we refer to this approximation as the Laplace encoded
> energy.

The census entry `AIF.Belief S` is the categorical carrier
`R1ThreeAxes.Belief S`: a nonnegative mass function summing to one.  A token
set is one value of its state type, a `SlowBelief` is the same distribution at
the fixed rung type, and the click rollout's `ProbabilityKernel Unit S` is the
same distribution presented as a kernel.  `Holes.BeliefState` is instead a
channel-indexed Gaussian sufficient-statistic record; without a state space,
channel-to-state generative map, and discretisation it does not determine a
categorical belief.
-/

namespace DarkTower.AIF.BeliefRelations

open DarkTower.AIF
open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE

noncomputable section

/-- Extensionality for the census belief record. -/
theorem belief_ext {S : Type*} [Fintype S] {a b : Belief S}
    (h : a.p = b.p) : a = b := by
  cases a with
  | mk ap an as =>
    cases b with
    | mk bp bn bs =>
      cases h
      rfl

/-! ## Token states as point-mass beliefs -/

/-- Embed one token set as the point-mass census belief on the state space of
all token sets. -/
def tokenPointBelief {V : Type*} [Fintype V] [DecidableEq V]
    (s₀ : TokenState.TokenState V) : Belief (TokenState.TokenState V) where
  p := TokenState.observedBelief s₀
  nonneg := TokenState.observedBelief_nonneg s₀
  sum_one := TokenState.observedBelief_sum s₀

/-- The point-mass embedding is injective: it loses no token-state identity. -/
theorem tokenPointBelief_injective {V : Type*} [Fintype V] [DecidableEq V] :
    Function.Injective (tokenPointBelief (V := V)) := by
  intro s t h
  have hm := congrFun (congrArg R1ThreeAxes.Belief.p h) s
  by_contra hst
  simp [tokenPointBelief, TokenState.observedBelief, hst] at hm

/-- Uniform mass on the two token sets over `Unit` is a census belief. -/
def twoTokenMixture : Belief (TokenState.TokenState Unit) where
  p := fun _ => 1 / 2
  nonneg := by intro; norm_num
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ]
    norm_num [Fintype.card_finset]

/-- That genuine mixture is not the image of any single token state. -/
theorem twoTokenMixture_not_pointMass :
    ¬ ∃ s : TokenState.TokenState Unit, tokenPointBelief s = twoTokenMixture := by
  rintro ⟨s, h⟩
  have hm := congrFun (congrArg R1ThreeAxes.Belief.p h) s
  simp [tokenPointBelief, TokenState.observedBelief, twoTokenMixture] at hm

/-! ## `SlowBelief` -/

/-- The slow rung belief as the census carrier. -/
def slowToBelief (s : R1DeepTemporal.SlowBelief) : Belief BenefitBelief.Rung :=
  ⟨s.p, s.nonneg, s.sum_one⟩

/-- The census carrier at the rung type as a slow belief. -/
def beliefToSlow (b : Belief BenefitBelief.Rung) : R1DeepTemporal.SlowBelief :=
  ⟨b.p, b.nonneg, b.sum_one⟩

/-- The two records round-trip; neither carries data beyond the distribution
and its proofs. -/
theorem slow_belief_roundtrip (s : R1DeepTemporal.SlowBelief) :
    beliefToSlow (slowToBelief s) = s := by
  cases s
  rfl

theorem belief_slow_roundtrip (b : Belief BenefitBelief.Rung) :
    slowToBelief (beliefToSlow b) = b := by
  cases b
  rfl

/-- `SlowBelief.kernel` has exactly the mass of the corresponding census
belief. -/
theorem slow_kernel_eq_belief (s : R1DeepTemporal.SlowBelief) :
    s.kernel.mass () = (slowToBelief s).p := rfl

/-! ## Channel mean/variance records are not categorical beliefs -/

def zeroMeanZeroVariance : Holes.BeliefState where
  mean := fun _ => 0
  variance := fun _ => ⟨0, le_rfl⟩

def zeroMeanUnitVariance : Holes.BeliefState where
  mean := fun _ => 0
  variance := fun _ => ⟨1, zero_le_one⟩

/-- Means alone do not determine even the Laplace record: equal channel means
can carry different variances.  A fortiori no mean-only categorical adapter is
lossless. -/
theorem equal_means_different_laplace_beliefs :
    zeroMeanZeroVariance.mean = zeroMeanUnitVariance.mean ∧
      zeroMeanZeroVariance ≠ zeroMeanUnitVariance := by
  constructor
  · rfl
  · intro h
    have hv := congrArg
      (fun b : Holes.BeliefState => (b.variance Holes.Channel.loopHealth).value) h
    norm_num [zeroMeanZeroVariance, zeroMeanUnitVariance] at hv

/-! ## The click rollout's kernel belief -/

/-- A normalized Unit-indexed kernel is a census belief. -/
def kernelToBelief {S : Type*} [Fintype S]
    (q : ProbabilityKernel Unit S) : Belief S where
  p := q.mass ()
  nonneg := q.nonnegative ()
  sum_one := kernel_sum q ()

/-- Present a census belief as a Unit-indexed kernel. -/
def beliefToKernel {S : Type*} [Fintype S] (b : Belief S) : ProbabilityKernel Unit S :=
  finiteKernel (fun _ => b.p) (fun _ => b.nonneg) (fun _ => b.sum_one)

/-- Kernel to belief and back preserves every mass used by rollout. -/
theorem kernel_belief_mass_roundtrip {S : Type*} [Fintype S]
    (q : ProbabilityKernel Unit S) :
    (beliefToKernel (kernelToBelief q)).mass = q.mass := by
  funext u s
  cases u
  rfl

/-- Belief to kernel and back is a full record round-trip. -/
theorem belief_kernel_roundtrip {S : Type*} [Fintype S] (b : Belief S) :
    kernelToBelief (beliefToKernel b) = b := by
  cases b
  rfl

/-- Packaging the click's initial kernel into the rollout forward model yields
exactly the same census belief. -/
theorem kernelForwardModel_initialBelief_eq
    {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    (initial : ProbabilityKernel Unit S) (transition : ProbabilityKernel S S)
    (observation : ProbabilityKernel S O) :
    initialBeliefAsBelief
        (kernelForwardModel initial transition observation) = kernelToBelief initial := by
  apply belief_ext
  rfl

/-- Exact click-grain instance: the point kernel at the empty token state is
the point-mass census belief there. -/
theorem empty_token_initial_exact {V : Type*} [Fintype V] [DecidableEq V] :
    kernelToBelief (point (∅ : Finset V)) = tokenPointBelief (∅ : Finset V) := by
  apply belief_ext
  funext s
  rfl

#print axioms tokenPointBelief_injective
#print axioms twoTokenMixture_not_pointMass
#print axioms slow_belief_roundtrip
#print axioms belief_slow_roundtrip
#print axioms slow_kernel_eq_belief
#print axioms equal_means_different_laplace_beliefs
#print axioms kernel_belief_mass_roundtrip
#print axioms belief_kernel_roundtrip
#print axioms kernelForwardModel_initialBelief_eq
#print axioms empty_token_initial_exact

end

end DarkTower.AIF.BeliefRelations
