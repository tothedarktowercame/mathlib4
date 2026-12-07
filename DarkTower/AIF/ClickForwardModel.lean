import DarkTower.AIF.BeliefRelations
import DarkTower.AIF.ModelRelations
import DarkTower.WarMachine.WantFreeEnergy

/-!
# The click-grain cascade forward model

Da Costa et al. 2020 list the generative-model components at
`refs/dacosta2020.txt:310-322` (copied exactly from the extracted text):

>                  parameterised by a vector of positive reals.
> X•i , Xki        ith column and (k,i)th element of matrix X.                   Matrix indexing convention.
> ·, ⊗, ,        Respectively inner product, Kronecker product,              Operation on vectors and matrices.
>                element-wise product and element-wise power.
>               Following existing active inference literature, we
>              adopt the convention X · Y := X T Y for matrices.
>    A               Likelihood matrix. The probability of the               Random variable over the subset of
>                 state-outcome pair oτ , sτ is given by oτ · Asτ .             Mn×m (R) with Pcolumns in
>                                                                              {x ∈ Rk |xi > 0, i xi = 1}.
>    B        Matrix of transition probabilities from one state to the      Matrix in Mm×m (R)Pwith columns in
>               next state given action πτ −1 . The probability of             {x ∈ Rk |xi > 0, i xi = 1}.
>               possible state sτ , given sτ −1 and action πτ −1 is
>                                sτ · Bπτ −1 sτ −1 .

The outcome likelihood is not newly stipulated here. It is the existing
`CascadeCoApplyG.Candidate.observation` field. `scoreCascadeCo`,
`CascadeCoApplyGNovelty.scoreCascadeCoN`, `WantFreeEnergy.scoreCascadeCo'`, and
`WantFreeEnergy.scoreCascadeCoN'` all pass that same kernel to their scoring
path. For the default outcome type it is a normalized likelihood from token
states to the five `CTauClassPreference.EndingClass` values. This is the Lean
carrier corresponding to RD-R4's reading of the live path: “At the horizon,
each token state is mapped deterministically”.
-/

namespace DarkTower.AIF.ClickForwardModel

open DarkTower.AIF
open DarkTower.AIF.BeliefRelations
open DarkTower.WarMachine
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.CascadeCoApplyG
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CTauClassPreference
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout

noncomputable section

/-- Package exactly the initial, enabled-frontier transition, and outcome
likelihood carried by a cascade candidate as the census `ForwardModel`. -/
def clickForwardModel
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
    (candidate : Candidate ι V O) (pat : ι → InterpretedPattern V) :
    ForwardModel (Finset V) O Unit :=
  kernelForwardModel candidate.initial (coKernel pat) candidate.observation

/-- The census transition projection is pointwise the existing co-application
kernel used by cascade scoring. -/
theorem clickForwardModel_transition
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
    (candidate : Candidate ι V O) (pat : ι → InterpretedPattern V)
    (s s' : Finset V) :
    AIF.transition (clickForwardModel candidate pat) () s s' =
      (coKernel pat).mass s s' := by
  exact (kernelForwardModel_preserves_mass
    candidate.initial (coKernel pat) candidate.observation).2.1 s s'

/-- The census likelihood projection is pointwise the candidate's existing
observation kernel, the one consumed by `scoreCascadeCoN'`. -/
theorem clickForwardModel_likelihood
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
    (candidate : Candidate ι V O) (pat : ι → InterpretedPattern V)
    (s : Finset V) (o : O) :
    AIF.likelihood (clickForwardModel candidate pat) s o =
      candidate.observation.mass s o := by
  exact congrFun (congrFun (kernelForwardModel_preserves_mass
    candidate.initial (coKernel pat) candidate.observation).2.2 s) o

/-- The census initial belief is exactly the kernel belief from which this
candidate's rollout starts. -/
theorem clickForwardModel_initialBelief
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
    (candidate : Candidate ι V O) (pat : ι → InterpretedPattern V) :
    AIF.initialBeliefAsBelief (clickForwardModel candidate pat) =
      kernelToBelief candidate.initial := by
  exact kernelForwardModel_initialBelief_eq
    candidate.initial (coKernel pat) candidate.observation

/-- At every scoring epoch, the pushed outcome distribution inspected by
`scoreWithKernel'` (and hence by `scoreCascadeCoN'` after its pattern/refusal
checks) is the census predictive outcome of this one model. -/
theorem clickForwardModel_predictedOutcome_eq_score_row
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
    (candidate : Candidate ι V O) (pat : ι → InterpretedPattern V)
    (t : ℕ) (o : O) :
    PolicyRollout.predictedOutcome (clickForwardModel candidate pat)
        (fun _ => ()) (t + 1) o =
      (push (prediction candidate.initial (coKernel pat) (t + 1))
        candidate.observation).mass () o := by
  symm
  exact scoreWithKernel_prediction_eq_predictedOutcome
    candidate.initial (coKernel pat) candidate.observation t o

/-! ## Exact two-token instance -/

open DarkTower.WarMachine.Proof2.CoApplicationKernel.ConflictFixture

/-- A five-class likelihood of the live class-emission shape for the existing
two-token transition fixture: reaching both target tokens is `focused`; every
other terminal token state is `stopTheLine`. -/
def fixtureEndingObservation : ProbabilityKernel (Finset Tok) EndingClass :=
  finiteKernel
    (fun s o =>
      if s = {Tok.a, Tok.b} then (if o = .focused then 1 else 0)
      else if o = .stopTheLine then 1 else 0)
    (by intro s o; split <;> split <;> norm_num)
    (by
      intro s
      by_cases hs : s = {Tok.a, Tok.b}
      · simp [hs]
      · simp [hs])

def fixtureCandidate : Candidate Idx Tok EndingClass where
  patterns := some Proof2.CoApplicationAtMachine.fixturePat
  initial := point ∅
  observation := fixtureEndingObservation

/-- After one step the model assigns `16/25` to the focused ending class and
the remaining `9/25` to stop-the-line; the other three ending classes have
zero mass. This is the full five-class distribution, not bare arithmetic. -/
theorem clickForwardModel_fixture_one_step :
    let M := clickForwardModel fixtureCandidate
      Proof2.CoApplicationAtMachine.fixturePat
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 EndingClass.focused = 16 / 25 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 EndingClass.stopTheLine = 9 / 25 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 EndingClass.related = 0 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 EndingClass.unrelated = 0 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 EndingClass.notYetEvaluated = 0 := by
  simp only [clickForwardModel, PolicyRollout.predictedOutcome,
    PolicyRollout.rolloutState, kernelForwardModel]
  rw [show (Finset.univ : Finset (Finset Tok)) =
    {∅, {Tok.a}, {Tok.b}, {Tok.a, Tok.b}} by decide]
  simp [fixtureCandidate, fixtureEndingObservation, point, coKernel, finiteKernel]
  constructor
  · change Proof2.CoApplicationAtMachine.machineCoApplyKernel
      Proof2.CoApplicationAtMachine.fixturePat ∅ {Tok.a, Tok.b} = 16 / 25
    rw [Proof2.CoApplicationAtMachine.machineKernel_fixture_both]
    norm_num
  · have hsum := kernel_sum
      (coKernel Proof2.CoApplicationAtMachine.fixturePat) ∅
    rw [show (Finset.univ : Finset (Finset Tok)) =
      {∅, {Tok.a}, {Tok.b}, {Tok.a, Tok.b}} by decide] at hsum
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hsum ⊢
    have hboth : (coKernel Proof2.CoApplicationAtMachine.fixturePat).mass
        ∅ {Tok.a, Tok.b} = 16 / 25 := by
      change Proof2.CoApplicationAtMachine.machineCoApplyKernel
        Proof2.CoApplicationAtMachine.fixturePat ∅ {Tok.a, Tok.b} = 16 / 25
      rw [Proof2.CoApplicationAtMachine.machineKernel_fixture_both]
      norm_num
    rw [if_neg (by decide : (∅ : Finset Tok) ≠ {Tok.a, Tok.b}),
      if_neg (by decide : ({Tok.a} : Finset Tok) ≠ {Tok.a, Tok.b}),
      if_neg (by decide : ({Tok.b} : Finset Tok) ≠ {Tok.a, Tok.b})]
    norm_num [coKernel, finiteKernel] at hsum hboth ⊢
    linarith

#print axioms clickForwardModel_transition
#print axioms clickForwardModel_likelihood
#print axioms clickForwardModel_initialBelief
#print axioms clickForwardModel_predictedOutcome_eq_score_row
#print axioms clickForwardModel_fixture_one_step

end

end DarkTower.AIF.ClickForwardModel
