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

/-- **RETIRED 2026-12-07 for H>1 — one fixed observation kernel; a click's
observation depends on the step.** Use `clickForwardModelClocked`.

Package exactly the initial, enabled-frontier transition, and outcome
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

/-! ## The click model on a clock-extended state

Da Costa's likelihood is one fixed matrix `A`, not a time-indexed family.
The click's step-dependent emission therefore becomes one fixed likelihood
after adjoining the step clock to the hidden state.  The definitions here are
at the lower `ForwardModel` boundary; `WantFreeEnergyClocked` proves the same
construction preserves the complete horizon score, while
`WantFreeEnergyIndexed.clickObservationFamily` supplies the production
waiting/terminal kernels.
-/

def clickClockAt (H n : ℕ) (h : n ≤ H) : Fin (H + 1) :=
  ⟨n, Nat.lt_succ_iff.mpr h⟩

def clickClockSucc (H : ℕ) (c : Fin (H + 1)) : Fin (H + 1) :=
  if h : c.val < H then ⟨c.val + 1, Nat.succ_lt_succ h⟩
  else ⟨H, Nat.lt_succ_self H⟩

def clickClockReadIndex (H : ℕ) (hH : 0 < H) (c : Fin (H + 1)) : Fin H :=
  if h : c.val = 0 then ⟨0, hH⟩ else ⟨c.val - 1, by omega⟩

theorem clickClockReadIndex_scored (H : ℕ) (hH : 0 < H) (t : Fin H) :
    clickClockReadIndex H hH
        (clickClockAt H (t.val + 1) (Nat.succ_le_iff.mpr t.isLt)) = t := by
  apply Fin.ext
  simp [clickClockReadIndex, clickClockAt]

/-- The production case split, abstracted over its two kernels: steps before
the horizon use `waiting`; the horizon step uses `terminal`.  Downstream,
`waiting` and `terminal` are respectively `clickEndingObservation` with
`Inputs.terminal = false` and `true`. -/
def clickObservationSchedule {X : Type*} {O : Type} [Fintype X] [Fintype O]
    (H : ℕ) (waiting terminal : ProbabilityKernel X O) (t : Fin H) :
    ProbabilityKernel X O :=
  if t.val + 1 = H then terminal else waiting

def clickClockedInitial {X : Type*} [Fintype X] (H : ℕ)
    (q : ProbabilityKernel Unit X) :
    ProbabilityKernel Unit (X × Fin (H + 1)) :=
  finiteKernel
    (fun _ z => q.mass () z.1 *
      if z.2 = clickClockAt H 0 (Nat.zero_le H) then 1 else 0)
    (by intro _ z; exact mul_nonneg (q.nonnegative () z.1) (by split <;> positivity))
    (by
      intro _
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      simp [kernel_sum])

def clickClockedTransition {X : Type*} [Fintype X] (H : ℕ)
    (b : ProbabilityKernel X X) :
    ProbabilityKernel (X × Fin (H + 1)) (X × Fin (H + 1)) :=
  finiteKernel
    (fun z z' => b.mass z.1 z'.1 *
      if z'.2 = clickClockSucc H z.2 then 1 else 0)
    (by intro z z'; exact mul_nonneg (b.nonnegative z.1 z'.1) (by split <;> positivity))
    (by
      intro z
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      simp [kernel_sum])

def clickClockedLikelihood {X : Type*} {O : Type} [Fintype X] [Fintype O]
    (H : ℕ) (hH : 0 < H) (waiting terminal : ProbabilityKernel X O) :
    ProbabilityKernel (X × Fin (H + 1)) O :=
  finiteKernel
    (fun z o => (clickObservationSchedule H waiting terminal
      (clickClockReadIndex H hH z.2)).mass z.1 o)
    (by intro z o; exact (clickObservationSchedule H waiting terminal _).nonnegative _ _)
    (by intro z; exact kernel_sum (clickObservationSchedule H waiting terminal _) _)

/-- The census forward model for a click: one fixed likelihood on hidden state
extended by a saturating clock.  The Clojure supplies the two observation
kernels through its fixed class-emission inputs and the `terminal?` case. -/
def clickForwardModelClocked
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
    (candidate : Candidate ι V O) (pat : ι → InterpretedPattern V)
    (H : ℕ) (hH : 0 < H)
    (waiting terminal : ProbabilityKernel (Finset V) O) :
    ForwardModel (Finset V × Fin (H + 1)) O Unit :=
  kernelForwardModel (clickClockedInitial H candidate.initial)
    (clickClockedTransition H (coKernel pat))
    (clickClockedLikelihood H hH waiting terminal)

/-- Forgetting the deterministic clock from one transition leaves exactly the
click's co-application transition mass. -/
theorem clickForwardModelClocked_transition_projects
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
    (candidate : Candidate ι V O) (pat : ι → InterpretedPattern V)
    (H : ℕ) (hH : 0 < H) (waiting terminal : ProbabilityKernel (Finset V) O)
    (s s' : Finset V) (c : Fin (H + 1)) :
    ∑ c' : Fin (H + 1), AIF.transition
        (clickForwardModelClocked candidate pat H hH waiting terminal)
        () (s, c) (s', c') = (coKernel pat).mass s s' := by
  simp [clickForwardModelClocked, AIF.transition, kernelForwardModel,
    clickClockedTransition, finiteKernel]

/-- At scored clock `t+1`, the one fixed likelihood reads precisely member
`t` of the waiting/terminal observation schedule. -/
theorem clickForwardModelClocked_observation_at
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
    (candidate : Candidate ι V O) (pat : ι → InterpretedPattern V)
    (H : ℕ) (hH : 0 < H) (waiting terminal : ProbabilityKernel (Finset V) O)
    (t : Fin H) (s : Finset V) (o : O) :
    AIF.likelihood (clickForwardModelClocked candidate pat H hH waiting terminal)
        (s, clickClockAt H (t.val + 1) (Nat.succ_le_iff.mpr t.isLt)) o =
      (clickObservationSchedule H waiting terminal t).mass s o := by
  simp [clickForwardModelClocked, AIF.likelihood, kernelForwardModel,
    clickClockedLikelihood, finiteKernel, clickClockReadIndex_scored]

/-- At horizon one there is no waiting scored step.  Consequently the new
model's scored likelihood equals the retired model's likelihood when its
terminal kernel is the candidate kernel.  Whole-model equality is ill-typed:
their hidden states are respectively `Finset V × Fin 2` and `Finset V`. -/
theorem clickForwardModelClocked_horizon_one_likelihood
    {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]
    (candidate : Candidate ι V O) (pat : ι → InterpretedPattern V)
    (waiting : ProbabilityKernel (Finset V) O) (s : Finset V) (o : O) :
    AIF.likelihood
        (clickForwardModelClocked candidate pat 1 (by decide) waiting candidate.observation)
        (s, clickClockAt 1 1 (by decide)) o =
      AIF.likelihood (clickForwardModel candidate pat) s o := by
  rw [clickForwardModelClocked_observation_at candidate pat 1 (by decide)
    waiting candidate.observation ⟨0, by decide⟩ s o]
  simp [clickObservationSchedule, clickForwardModel_likelihood]

/-- H=2, step one is the unconditional waiting observation. -/
theorem clickObservationSchedule_two_step_one {X : Type*} {O : Type}
    [Fintype X] [Fintype O] (waiting terminal : ProbabilityKernel X O) :
    clickObservationSchedule 2 waiting terminal ⟨0, by decide⟩ = waiting := by
  simp [clickObservationSchedule]

/-- H=2, step two is the terminal ending-class observation. -/
theorem clickObservationSchedule_two_step_two {X : Type*} {O : Type}
    [Fintype X] [Fintype O] (waiting terminal : ProbabilityKernel X O) :
    clickObservationSchedule 2 waiting terminal ⟨1, by decide⟩ = terminal := by
  simp [clickObservationSchedule]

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
#print axioms clickForwardModelClocked_transition_projects
#print axioms clickForwardModelClocked_observation_at
#print axioms clickForwardModelClocked_horizon_one_likelihood
#print axioms clickObservationSchedule_two_step_one
#print axioms clickObservationSchedule_two_step_two

end

end DarkTower.AIF.ClickForwardModel
