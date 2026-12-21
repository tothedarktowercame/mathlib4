import DarkTower.AIF.Terms
import DarkTower.WarMachine.CascadeEFE
import DarkTower.WarMachine.VariationalFreeEnergyWitness

/-!
# Relations to the remaining `Holes` model and F declarations

Da Costa et al. (2020) list: “A Likelihood matrix. The probability of the
state-outcome pair” and “B Matrix of transition probabilities from one state to
the next state given action” (`refs/dacosta2020.txt:310-322`). The same table
describes their columns as probability vectors. `PolicyRollout.ForwardModel`
also carries the initial-state distribution `q₀`.

Parr, Pezzulo and Friston (2022), eq. B.2, state:
“F(π) = E_Q(s|π)[ln Q(s|π) − ln P(o,s|π)] ≥ −ln P(o|π)”
(`refs/parr2022.txt:12505-12514`). This is the discrete census F.

Buckley et al. (2017) say that Laplace encoded energy is “a quadratic sum of
prediction errors (difference between expected and actual brain states given
sensory data) modulated by expected variances (or inverse precisions)”
(`refs/buckley2017.txt:215-220`). This is the Gaussian family represented by
`Holes.variationalFreeEnergy`.

## Two quantities called F (diagram queue DQ10)

`Holes.variationalFreeEnergy` is one half the mean over channels of
precision times squared error. It is **not** the `F` of `AIF.Turn`.
`Turn`'s `F` for a policy is the discrete quantity of eq. B.2, and for a
trial it is minus the logarithm of the evidence
(`Smoothing.freeEnergy_eq_neg_log_evidence`). The older quantity has no
likelihood, prior or belief over states among its arguments, so neither can
be computed from the other. The only relation stated is that both are 0 in
one degenerate case (`zero_case_agrees`); `gaussian_reference_is_one`
evaluates the older quantity alone. Wherever the
specification of a turn, a trial or a record says `F`, it means `Turn`'s. The
older definition keeps its name in `Holes.lean`, which is not edited here: it
has 68 importers and its declarations are cited by line in records. Read
`Holes.variationalFreeEnergy` as "the half mean of weighted squared error".

The two `GenerativeModel` carriers are not mutually convertible without extra
data. The census has one observation type, controlled `A` and `B`, and `q₀`;
the Holes structure has a vertex-indexed outcome sigma type, kernel `A`, kernel
`B`, and a normalized policy prior, but no initial-state distribution. The
component adapters below show that census `A` and `B` themselves lose no
values. They deliberately do not invent the missing `q₀`, vertex embedding,
policy-index/action map, or policy prior.
-/

namespace DarkTower.AIF.HolesModelRelations

open DarkTower.WarMachine
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyVariationalFreeEnergy

noncomputable section

/-! ## Generative-model components -/

/-- The census observation matrix as the same finite-support kernel carrier
used by the Holes model (before its outcomes are vertex-tagged). -/
def forwardObservationKernel {S O U : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O]
    (M : ForwardModel S O U) : ProbabilityKernel S O :=
  finiteKernel M.A M.A_nonneg M.A_colsum

/-- The census controlled transition matrix as the Holes transition kernel. -/
def forwardTransitionKernel {S O U : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O]
    (M : ForwardModel S O U) : TransitionKernel S U :=
  finiteKernel (fun su s' => M.B su.2 su.1 s')
    (fun su s' => M.B_nonneg su.2 su.1 s')
    (fun su => M.B_rowsum su.2 su.1)

theorem forwardObservationKernel_mass {S O U : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O]
    (M : ForwardModel S O U) (s : S) (o : O) :
    (forwardObservationKernel M).mass s o = M.A s o := rfl

theorem forwardTransitionKernel_mass {S O U : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O]
    (M : ForwardModel S O U) (s : S) (u : U) (s' : S) :
    (forwardTransitionKernel M).mass (s, u) s' = M.B u s s' := rfl

/-- Equality of the two adapted kernels recovers every `A` and `B` value; the
component conversion itself loses neither matrix. -/
theorem forward_kernels_recover_A_B {S O U : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O]
    (first second : ForwardModel S O U)
    (hA : forwardObservationKernel first = forwardObservationKernel second)
    (hB : forwardTransitionKernel first = forwardTransitionKernel second) :
    first.A = second.A ∧ first.B = second.B := by
  constructor
  · funext s o
    exact congrFun (congrFun (congrArg ProbabilityKernel.mass hA) s) o
  · funext u s s'
    exact congrFun (congrFun (congrArg ProbabilityKernel.mass hB) (s, u)) s'

/-- Conversely, equal `A` and `B` imply equal component kernels even when the
forward models have different `q₀`; hence these components cannot recover the
whole census model. -/
theorem forward_kernels_lose_q₀ {S O U : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O]
    (first second : ForwardModel S O U) (hA : first.A = second.A)
    (hB : first.B = second.B) (hq₀ : first.q₀ ≠ second.q₀) :
    (∀ s o, (forwardObservationKernel first).mass s o =
      (forwardObservationKernel second).mass s o) ∧
      (∀ s u s', (forwardTransitionKernel first).mass (s, u) s' =
        (forwardTransitionKernel second).mass (s, u) s') ∧
      first ≠ second := by
  constructor
  · intro s o
    exact congrFun (congrFun hA s) o
  constructor
  · intro s u s'
    exact congrFun (congrFun (congrFun hB u) s) s'
  · intro equal
    exact hq₀ (congrArg ForwardModel.q₀ equal)

/-! ## Variational free energy -/

/-- Exact Gaussian-channel formula: one half the arithmetic mean of
precision-weighted squared errors over the declared channels. -/
theorem holes_variationalFreeEnergy_formula (precision : PrecisionMap)
    (error : Channel → ℝ) :
    (Holes.variationalFreeEnergy precision error).value =
      (1 / 2 : ℝ) *
        ((Channel.all.map fun k => (precision k).value * (error k) ^ 2).foldl (· + ·) 0 /
          Channel.all.length) := rfl

/-- The two definitions agree in the degenerate zero-information case: the
Gaussian errors vanish, while a one-state discrete posterior equals its joint. -/
theorem zero_case_agrees (precision : PrecisionMap) :
    (Holes.variationalFreeEnergy precision (fun _ => 0)).value = 0 ∧
      AIF.variationalFreeEnergy (S := Unit) (fun _ => 1) (fun _ => 1) (fun _ => 1) = 0 := by
  constructor
  · simp [Holes.variationalFreeEnergy, Channel.all]
  · simp [AIF.variationalFreeEnergy, PolicyVariationalFreeEnergy.variationalFreeEnergy,
      qsupport]

/-- A nonzero Gaussian reference has value one. It has no discrete `lik`,
`prior`, or `q` arguments from which the census F could recover that value. -/
theorem gaussian_reference_is_one :
    Holes.variationalFreeEnergy
        (fun _ => ⟨VariationalFreeEnergyWitness.gaussianReference.precision, by
          norm_num [VariationalFreeEnergyWitness.gaussianReference]⟩)
        (fun _ => VariationalFreeEnergyWitness.gaussianReference.predictionError) =
      ⟨VariationalFreeEnergyWitness.gaussianReference.expectedVariationalF⟩ :=
  VariationalFreeEnergyWitness.constantGaussianReference

end
end DarkTower.AIF.HolesModelRelations

#print axioms DarkTower.AIF.HolesModelRelations.forward_kernels_recover_A_B
#print axioms DarkTower.AIF.HolesModelRelations.forward_kernels_lose_q₀
#print axioms DarkTower.AIF.HolesModelRelations.holes_variationalFreeEnergy_formula
#print axioms DarkTower.AIF.HolesModelRelations.zero_case_agrees
#print axioms DarkTower.AIF.HolesModelRelations.gaussian_reference_is_one
