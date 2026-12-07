import DarkTower.AIF.ClickForwardModel

/-!
# The click's ending-class observation rule

Da Costa et al. describe the likelihood at `refs/dacosta2020.txt:316-318`:

> A               Likelihood matrix. The probability of the               Random variable over the subset of
> state-outcome pair oτ , sτ is given by oτ · Asτ .             Mn×m (R) with Pcolumns in
> {x ∈ Rk |xi > 0, i xi = 1}.

This file states the production rule read from
`futon2.aif.observation-model/class-of-state`, reached through
`class-predictive`, `evaluate :exact-enumeration`, and `query`. RD-R4 says:

> At the horizon, each token state is mapped deterministically

Before the horizon every state emits `notYetEvaluated`. At the horizon, a
state containing an acceptance token belonging to the candidate's own target
emits the resolved target class. If the model carries a benefit-below token
and that token is absent, it emits `unrelated`; without an own acceptance it
emits `stopTheLine`.

The Clojure value `:unknown` is not a class: `class-of-state` raises the typed
refusal `:class-unknown-no-scalar-g`. Accordingly these inputs represent the
validated side of that boundary: `targetClass = none` means the target has no
class entry (and therefore emits `stopTheLine`), while a resolved entry is an
`EndingClass`. No unknown value is silently forced into this kernel.
-/

namespace DarkTower.AIF.ClickEndingObservation

open scoped BigOperators
open DarkTower.AIF
open DarkTower.AIF.ClickForwardModel
open DarkTower.WarMachine
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.CascadeCoApplyG
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CTauClassPreference
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout

noncomputable section

/-- Fixed, validated inputs read by one invocation of the production
`class-of-state`. `terminal = false` represents `tau < horizon`; the caller
sets it from those two integers. -/
structure Inputs (Target Token : Type*) [DecidableEq Target] [DecidableEq Token] where
  target : Target
  tokenTarget : Token → Target
  acceptance : Finset Token
  targetClass : Option EndingClass
  benefitBelowToken : Option Token
  terminal : Bool

/-- Whether this state contains an acceptance token of the candidate's own
target. The Clojure implementation uses `some` over `acceptance` with the same
two tests. -/
def hasOwnAcceptance {Target Token : Type*} [DecidableEq Target] [DecidableEq Token]
    (i : Inputs Target Token) (s : Finset Token) : Bool :=
  i.acceptance.toList.any fun token =>
    decide (i.tokenTarget token = i.target) && decide (token ∈ s)

/-- The validated production `class-of-state` rule. -/
def endingClass {Target Token : Type*} [DecidableEq Target] [DecidableEq Token]
    (i : Inputs Target Token) (s : Finset Token) : EndingClass :=
  if !i.terminal then .notYetEvaluated
  else if !hasOwnAcceptance i s then .stopTheLine
  else match i.targetClass with
    | none => .stopTheLine
    | some c => match i.benefitBelowToken with
      | some token => if token ∈ s then c else .unrelated
      | none => c

/-- The deterministic likelihood used by the click after validation. -/
def clickEndingObservation {Target Token : Type*}
    [Fintype Token] [DecidableEq Target] [DecidableEq Token]
    (i : Inputs Target Token) : ProbabilityKernel (Finset Token) EndingClass :=
  finiteKernel (fun s c => if endingClass i s = c then 1 else 0)
    (by intro s c; split <;> norm_num)
    (by intro s; simp)

/-- Every row of the click observation likelihood is normalized. -/
theorem clickEndingObservation_rowsum {Target Token : Type*}
    [Fintype Token] [DecidableEq Target] [DecidableEq Token]
    (i : Inputs Target Token) (s : Finset Token) :
    ∑ c, (clickEndingObservation i).mass s c = 1 :=
  kernel_sum (clickEndingObservation i) s

/-- Every row is exactly the point mass at `endingClass i s`. -/
theorem clickEndingObservation_point_mass {Target Token : Type*}
    [Fintype Token] [DecidableEq Target] [DecidableEq Token]
    (i : Inputs Target Token) (s : Finset Token) (c : EndingClass) :
    (clickEndingObservation i).mass s c =
      if endingClass i s = c then 1 else 0 := rfl

/-- A candidate carrying the production observation rule. -/
def candidateWithClickObservation
    {ι Target Token : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Token] [DecidableEq Target] [DecidableEq Token]
    (patterns : Option (ι → InterpretedPattern Token))
    (initial : ProbabilityKernel Unit (Finset Token))
    (i : Inputs Target Token) : Candidate ι Token EndingClass where
  patterns := patterns
  initial := initial
  observation := clickEndingObservation i

/-- The assembled census model's likelihood is one on the production rule's
class and zero on every other class. -/
theorem clickForwardModel_likelihood_eq_endingClass
    {ι Target Token : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Token] [DecidableEq Target] [DecidableEq Token]
    (patterns : Option (ι → InterpretedPattern Token))
    (initial : ProbabilityKernel Unit (Finset Token))
    (i : Inputs Target Token) (pat : ι → InterpretedPattern Token)
    (s : Finset Token) (c : EndingClass) :
    AIF.likelihood
        (clickForwardModel (candidateWithClickObservation patterns initial i) pat) s c =
      if endingClass i s = c then 1 else 0 := by
  rw [ClickForwardModel.clickForwardModel_likelihood]
  rfl

/-- At scoring depth `t+1`, the probability of class `c` is precisely the
total census rollout mass of states that the production rule sends to `c`. -/
theorem clickForwardModel_predictedOutcome_eq_class_fiber
    {ι Target Token : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Token] [DecidableEq Target] [DecidableEq Token]
    (patterns : Option (ι → InterpretedPattern Token))
    (initial : ProbabilityKernel Unit (Finset Token))
    (i : Inputs Target Token) (pat : ι → InterpretedPattern Token)
    (t : ℕ) (c : EndingClass) :
    PolicyRollout.predictedOutcome
        (clickForwardModel (candidateWithClickObservation patterns initial i) pat)
        (fun _ => ()) (t + 1) c =
      ∑ s, if endingClass i s = c
        then (prediction initial (coKernel pat) (t + 1)).mass () s else 0 := by
  rw [ClickForwardModel.clickForwardModel_predictedOutcome_eq_score_row]
  unfold push
  simp only [finiteKernel, candidateWithClickObservation,
    clickEndingObservation_point_mass]
  apply Finset.sum_congr rfl
  intro s _
  split <;> simp_all

/-! ## Relation to the earlier two-token fixture -/

open DarkTower.WarMachine.Proof2.CoApplicationKernel.ConflictFixture

/-- The production inputs corresponding to the fixture's prose: both tokens
are own-target acceptance tokens, the resolved class is focused, there is no
benefit gate, and the evaluation is terminal. -/
def fixtureRuleInputs : Inputs Unit Tok where
  target := ()
  tokenTarget := fun _ => ()
  acceptance := {Tok.a, Tok.b}
  targetClass := some .focused
  benefitBelowToken := none
  terminal := true

/-- The old fixture likelihood is not the click rule for those inputs. At the
singleton state `{a}`, the fixture emits `stopTheLine`, while production's
existential own-acceptance rule emits `focused`. -/
theorem fixtureEndingObservation_differs_at_singleton :
    ClickForwardModel.fixtureEndingObservation.mass {Tok.a} .stopTheLine = 1 ∧
      (clickEndingObservation fixtureRuleInputs).mass {Tok.a} .stopTheLine = 0 := by
  norm_num [ClickForwardModel.fixtureEndingObservation, clickEndingObservation,
    fixtureRuleInputs, endingClass, hasOwnAcceptance, finiteKernel]
  constructor
  · intro h
    exact ((by decide : ({Tok.a} : Finset Tok) ≠ {Tok.a, Tok.b}) h).elim
  · decide

/-! ## Horizon-one controls -/

/-- The same validated inputs before the horizon. -/
def fixtureWaitingInputs : Inputs Unit Tok :=
  { fixtureRuleInputs with terminal := false }

/-- The fixture transition leaves the token state empty exactly when both
theta-`4/5` patterns fail, with mass `(1/5)^2 = 1/25`. -/
theorem fixture_coKernel_empty :
    (coKernel Proof2.CoApplicationAtMachine.fixturePat).mass ∅ ∅ = 1 / 25 := by
  rw [show (coKernel Proof2.CoApplicationAtMachine.fixturePat).mass ∅ ∅ =
    Proof2.CoApplicationKernel.coApplyKernel
      Proof2.CoApplicationAtMachine.fixturePat
      Proof2.CoApplicationKernel.ConflictFixture.r ∅ ∅ by
        change Proof2.CoApplicationAtMachine.machineCoApplyKernel
          Proof2.CoApplicationAtMachine.fixturePat ∅ ∅ = _
        rw [Proof2.CoApplicationAtMachine.machineKernel_fixture]]
  unfold Proof2.CoApplicationKernel.coApplyKernel
  rw [Proof2.CoApplicationKernel.ConflictFixture.frontier_eq]
  have hpow : ({Idx.p, Idx.q} : Finset Idx).powerset =
      {∅, {Idx.p}, {Idx.q}, {Idx.p, Idx.q}} := by decide
  have h1 : (∅ : Finset Tok) ≠ {Tok.a} := by decide
  have h2 : (∅ : Finset Tok) ≠ {Tok.b} := by decide
  have h3 : (∅ : Finset Tok) ≠ {Tok.a, Tok.b} := by decide
  have d1 : ({Idx.p, Idx.q} : Finset Idx) \ {Idx.p} = {Idx.q} := by decide
  have d2 : ({Idx.p, Idx.q} : Finset Idx) \ {Idx.q} = {Idx.p} := by decide
  have hpq : Idx.p ∉ ({Idx.q} : Finset Idx) := by decide
  rw [hpow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Finset.prod_empty, Finset.sdiff_empty, Finset.prod_singleton,
    Finset.sdiff_self, Finset.biUnion_empty, Finset.union_empty,
    Finset.singleton_biUnion, Finset.empty_union, Finset.biUnion_insert,
    Finset.prod_insert hpq, d1, d2, Proof2.CoApplicationAtMachine.fixturePat,
    Proof2.CoApplicationKernel.ConflictFixture.pat, one_mul, mul_one]
  simp [h1, h2, h3]
  norm_num

/-- At horizon one, the production terminal rule maps every nonempty token
state to `focused`. Its exact predicted class distribution is therefore
focused `24/25`, stop-the-line `1/25`, and zero elsewhere. -/
theorem click_fixture_terminal_one_step :
    let M := clickForwardModel
      (candidateWithClickObservation
        (some Proof2.CoApplicationAtMachine.fixturePat) (point ∅) fixtureRuleInputs)
      Proof2.CoApplicationAtMachine.fixturePat
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 .focused = 24 / 25 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 .stopTheLine = 1 / 25 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 .related = 0 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 .unrelated = 0 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 .notYetEvaluated = 0 := by
  simp only
    [clickForwardModel_predictedOutcome_eq_class_fiber,
      fixtureRuleInputs, endingClass, hasOwnAcceptance]
  rw [show (Finset.univ : Finset (Finset Tok)) =
    {∅, {Tok.a}, {Tok.b}, {Tok.a, Tok.b}} by decide]
  constructor
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [prediction, push, point, finiteKernel]
    have hsum := kernel_sum (coKernel Proof2.CoApplicationAtMachine.fixturePat) ∅
    rw [show (Finset.univ : Finset (Finset Tok)) =
      {∅, {Tok.a}, {Tok.b}, {Tok.a, Tok.b}} by decide] at hsum
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hsum
    norm_num [finiteKernel, fixture_coKernel_empty] at hsum
    linarith
  · simp [prediction, push, point, finiteKernel]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [fixture_coKernel_empty]

/-- With the same candidate inputs marked nonterminal, every state emits
`notYetEvaluated`, so its predicted class distribution is the corresponding
point mass. -/
theorem click_fixture_waiting_one_step :
    let M := clickForwardModel
      (candidateWithClickObservation
        (some Proof2.CoApplicationAtMachine.fixturePat) (point ∅) fixtureWaitingInputs)
      Proof2.CoApplicationAtMachine.fixturePat
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 .focused = 0 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 .stopTheLine = 0 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 .related = 0 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 .unrelated = 0 ∧
    PolicyRollout.predictedOutcome M (fun _ => ()) 1 .notYetEvaluated = 1 := by
  simp only
    [clickForwardModel_predictedOutcome_eq_class_fiber,
      fixtureWaitingInputs, fixtureRuleInputs, endingClass]
  simp [prediction_normalised]

#print axioms clickEndingObservation_rowsum
#print axioms clickEndingObservation_point_mass
#print axioms clickForwardModel_likelihood_eq_endingClass
#print axioms clickForwardModel_predictedOutcome_eq_class_fiber
#print axioms fixtureEndingObservation_differs_at_singleton
#print axioms fixture_coKernel_empty
#print axioms click_fixture_terminal_one_step
#print axioms click_fixture_waiting_one_step

end

end DarkTower.AIF.ClickEndingObservation
