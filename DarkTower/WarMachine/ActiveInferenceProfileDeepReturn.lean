import DarkTower.WarMachine.ActiveInferenceProfileDeepStopping
import DarkTower.WarMachine.ReturnStopping
import DarkTower.AIF.OutsideKindOptional

/-!
# Operator hand-back inside the deep profile

Joe's 2026-12-27 decision makes hand-back an action inside the model, with a
transition, observation, cost, and preference—not a boundary outside it.
The operator's later answer is a separate, optional outside kind of the
construction level.  This follows the multiple-outcome-kind presentation in
Da Costa et al. 2020 (`holes/labs/wm-contract/refs/dacosta2020.txt:1273-1282`)
and Smith et al. 2022 (`holes/labs/wm-contract/refs/smith2022.txt:206`), and
the directly observed upper kind at `spm_MDP_VB_X.m:550`.

Three encodings were considered.

* The empty coherent unit is always generated, but already means “do nothing
  this step”.  Its existing `cascadeStep` transition is the empty
  co-application, and no existing definition assigns it a distinct return
  observation or preference.  Reading it as return would merge two actions.
* Adding `Unit` to the action type (`Finset I ⊕ Unit`) could distinguish the
  observation, transition, and preference, but changes the policy carrier and
  invalidates the proved `GeneratesUnits`, support, and run theorems.
* Chosen here: a distinguished fitted occurrence whose square asks the
  operator.  Its singleton is an ordinary coherent unit, so its fitted
  transition and yield determine its consequences and its outcome can carry
  its own cost/preference.  It is supported only when a positive-mass
  handed-over cascade generates it.  No proved action-support theorem changes.

The sources' stopping rule is the uncertainty test
(`holes/labs/wm-contract/refs/friston2018deep.pdf.txt:318-324`).  Ending a run
on the enacted return is the War Machine's addition, following Joe's ruling
of 2026-12-23.

The generic outside-kind machinery supplies `Two`, `withOutsideOptional`,
and `outsideJoinOptional`.  The War Machine additions are the operator as the
second observer and the typed `returned` ending.  A return is distinct from a
condition-settled run, a planned-length ending, and a construction build
bound.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision
open DarkTower.AIF.Cascade

universe u

namespace ActiveInferenceProfileDeep

variable {S₃ O₃ U₃ S₂ U₂ : Type*} {O₁ V I : Type u} {T₃ T₂ T₁ : ℕ}
  [Fintype S₃] [DecidableEq S₃] [Fintype O₃] [DecidableEq O₃]
  [Fintype U₃] [DecidableEq U₃] [Fintype S₂] [DecidableEq S₂]
  [Fintype U₂] [DecidableEq U₂] [Fintype O₁] [DecidableEq O₁]
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Nonempty S₂] [Nonempty (HandedOver V I)] [Nonempty (Finset V)] [Nonempty O₁]

/-- One-step predicted observation distribution of an action from a supplied
state belief. -/
noncomputable def predictedObservationOf
    (x : Trial (Finset V) O₁ (Finset I) T₁) (q : Finset V → ℝ)
    (unit : Finset I) (o : O₁) : ℝ :=
  ∑ s, q s * ∑ s', x.gen.model.B unit s s' * x.gen.model.A s' o

/-- Expected declared observation cost for one action. -/
noncomputable def expectedObservationCost
    (x : Trial (Finset V) O₁ (Finset I) T₁) (q : Finset V → ℝ)
    (cost : O₁ → ℝ) (unit : Finset I) : ℝ :=
  ∑ o, predictedObservationOf x q unit o * cost o

/-- Model obligations for the distinguished operator-return occurrence.
They say that return differs from an attempted unit and from the empty no-op,
has declared cost, can be valued by `C`, is possible under generated support,
and is not forced. -/
structure ReturnOccurrenceSemantics
    (p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁)
    (Ou : HandedOver V I → ℝ) (hOu : ∀ h, 0 ≤ Ou h)
    (hsum : ∑ h, Ou h = 1) where
  occurrence : I
  isOperatorAsk : I → Prop
  occurrence_is_ask : isOperatorAsk occurrence
  attemptUnit : Finset I
  attempt_ne_return : attemptUnit ≠ {occurrence}
  return_ne_noop : ({occurrence} : Finset I) ≠ ∅
  cost : O₁ → ℝ
  return_observation_differs_attempt :
    predictedObservationOf (p.actionTrialAt Ou hOu hsum)
      (p.constructionActionLink.descend Ou) {occurrence} ≠
    predictedObservationOf (p.actionTrialAt Ou hOu hsum)
      (p.constructionActionLink.descend Ou) attemptUnit
  return_observation_differs_noop :
    predictedObservationOf (p.actionTrialAt Ou hOu hsum)
      (p.constructionActionLink.descend Ou) {occurrence} ≠
    predictedObservationOf (p.actionTrialAt Ou hOu hsum)
      (p.constructionActionLink.descend Ou) ∅
  return_has_cost : expectedObservationCost (p.actionTrialAt Ou hOu hsum)
    (p.constructionActionLink.descend Ou) cost {occurrence} ≠ 0
  preference_can_value_return : ∃ τ o,
    0 < (p.actionTrialAt Ou hOu hsum).gen.C.mass τ o ∧
      0 < predictedObservationOf (p.actionTrialAt Ou hOu hsum)
        (p.constructionActionLink.descend Ou) {occurrence} o
  return_supported : ∃ (π : Policy (Finset I) T₁) (k : Fin T₁),
    0 < (p.constructionActionHabit.descend Ou hOu).weight π ∧ π k = {occurrence}
  return_not_forced : ∃ π : Policy (Finset I) T₁,
    0 < (p.constructionActionHabit.descend Ou hOu).weight π ∧
      ∀ k : Fin T₁, π k ≠ {occurrence}

/-! ## A third, action-caused ending -/

/-- A return-aware stopped action run returned exactly when its last enacted
action before the stop is the distinguished return unit. -/
abbrev Returned {S O U : Type u} {T : ℕ} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
    {x : Trial S O U T} {test : (S → ℝ) → Prop}
    (isReturn : U → Prop) (r : ReturnStoppedRun x test isReturn) : Prop :=
  r.halt.Returned

inductive DeepActionEnding where
  | returned
  | settled
  | lengthReached
deriving DecidableEq, Repr

noncomputable def deepActionEnding {S O U : Type u} {T : ℕ}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {x : Trial S O U T}
    {test : (S → ℝ) → Prop} (isReturn : U → Prop) [DecidablePred isReturn]
    (r : ReturnStoppedRun x test isReturn) : DeepActionEnding := by
  classical
  exact if Returned isReturn r then .returned
    else if r.halt.stop < T then .settled else .lengthReached

theorem deepActionEnding_returned_iff {S O U : Type u} {T : ℕ}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {x : Trial S O U T}
    {test : (S → ℝ) → Prop} (isReturn : U → Prop) [DecidablePred isReturn]
    (r : ReturnStoppedRun x test isReturn) :
    deepActionEnding isReturn r = .returned ↔ Returned isReturn r := by
  classical
  by_cases h : Returned isReturn r
  · simp [deepActionEnding, h]
  · by_cases hlt : r.halt.stop < T <;> simp [deepActionEnding, h, hlt]

theorem deepActionEnding_settled_iff {S O U : Type u} {T : ℕ}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {x : Trial S O U T}
    {test : (S → ℝ) → Prop} (isReturn : U → Prop) [DecidablePred isReturn]
    (r : ReturnStoppedRun x test isReturn) :
    deepActionEnding isReturn r = .settled ↔
      ¬ Returned isReturn r ∧ r.halt.stop < T := by
  classical
  by_cases hret : Returned isReturn r
  · simp [deepActionEnding, hret]
  · by_cases hlt : r.halt.stop < T <;> simp [deepActionEnding, hret, hlt]

theorem deepActionEnding_lengthReached_iff {S O U : Type u} {T : ℕ}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {x : Trial S O U T}
    {test : (S → ℝ) → Prop} (isReturn : U → Prop) [DecidablePred isReturn]
    (r : ReturnStoppedRun x test isReturn) :
    deepActionEnding isReturn r = .lengthReached ↔
      ¬ Returned isReturn r ∧ r.halt.stop = T := by
  classical
  by_cases hret : Returned isReturn r
  · simp [deepActionEnding, hret]
  · by_cases hlt : r.halt.stop < T
    · have hne : r.halt.stop ≠ T := by omega
      simp [deepActionEnding, hret, hlt, hne]
    · have heq : r.halt.stop = T :=
        Nat.le_antisymm r.halt.stop_le (Nat.le_of_not_gt hlt)
      simp [deepActionEnding, hret, hlt, heq]

theorem deepActionEnding_pairwise_disjoint :
    DeepActionEnding.returned ≠ .settled ∧
    DeepActionEnding.returned ≠ .lengthReached ∧
    DeepActionEnding.settled ≠ .lengthReached := by decide

theorem deepActionEnding_exhaustive {S O U : Type u} {T : ℕ}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {x : Trial S O U T}
    {test : (S → ℝ) → Prop} (isReturn : U → Prop) [DecidablePred isReturn]
    (r : ReturnStoppedRun x test isReturn) :
    deepActionEnding isReturn r = .returned ∨
    deepActionEnding isReturn r = .settled ∨
    deepActionEnding isReturn r = .lengthReached := by
  classical
  unfold deepActionEnding
  split_ifs <;> simp

/-! ## The operator answer above -/

/-- The construction level sees two kinds: the linked action estimate and
the operator's answer supplied from outside. -/
abbrev ConstructionKinds (linked answer : Type) := Two linked answer

/-- Optional operator answers instantiate the existing outside-kind join.
`none` means no answer at this construction step; `some` supplies its vector. -/
noncomputable def operatorAnswerJoin {S₁ linked answer S₂ : Type}
    [Fintype S₁] [Fintype linked] [Fintype answer]
    [DecidableEq linked] [DecidableEq answer]
    (L : Link linked S₁) :
    Join (∀ m, ConstructionKinds linked answer m) (S₁ × Option answer) S₂
      (Σ m, ConstructionKinds linked answer m) :=
  outsideJoinOptional L

/-- The construction-level posterior update induced by the two-kind join.
The optional receipt contributes through the join's outside likelihood arm;
with no receipt, that arm is neutral by
`softLikelihood_outsideOptional_none`. -/
noncomputable def operatorAnswerUpdate {S₁ linked answer S₂ : Type}
    [Fintype S₁] [Fintype linked] [Fintype answer] [Fintype S₂]
    [DecidableEq linked] [DecidableEq answer]
    (L : Link linked S₁)
    (A : S₂ → (∀ m, ConstructionKinds linked answer m) → ℝ)
    (X : S₁ × Option answer → ℝ) (prior : S₂ → ℝ) : Option (S₂ → ℝ) :=
  softUpdate ((operatorAnswerJoin (S₂ := S₂) L).kernel A)
    ((operatorAnswerJoin (S₂ := S₂) L).up X) prior

/-- With no operator receipt, the outside kind contributes no likelihood
factor: the joint likelihood is exactly the linked-kind likelihood. -/
theorem operatorAnswerLikelihood_none {S₁ linked answer S₂ : Type}
    [Fintype S₁] [Fintype linked] [Fintype answer]
    [DecidableEq linked] [DecidableEq answer]
    (L : Link linked S₁)
    (A : S₂ → (∀ m, ConstructionKinds linked answer m) → ℝ)
    (X : S₁ × Option answer → ℝ)
    (h : ∀ o : answer, outsideUpOptional L X false o = 0) (s : S₂) :
    softLikelihood ((operatorAnswerJoin (S₂ := S₂) L).kernel A)
        ((operatorAnswerJoin (S₂ := S₂) L).up X) s =
      softLikelihood (fun z (o : linked) =>
        marginal (Sf := ConstructionKinds linked answer) (A z) true o)
        (outsideUpOptional L X true) s :=
  softLikelihood_outsideOptional_none L A X h s

/-- With a supplied answer vector, the answer kind appears as its own
multiplicative likelihood factor beside the linked kind. -/
theorem operatorAnswerLikelihood_some {S₁ linked answer S₂ : Type}
    [Fintype S₁] [Fintype linked] [Fintype answer]
    [DecidableEq linked] [DecidableEq answer]
    (L : Link linked S₁)
    (A : S₂ → (∀ m, ConstructionKinds linked answer m) → ℝ)
    (X : S₁ × Option answer → ℝ) (z : Supplied answer)
    (hz : ∀ o, outsideUpOptional L X false o = z.vec o) (s : S₂) :
    softLikelihood ((operatorAnswerJoin (S₂ := S₂) L).kernel A)
        ((operatorAnswerJoin (S₂ := S₂) L).up X) s =
      softLikelihood (fun q (o : linked) =>
        marginal (Sf := ConstructionKinds linked answer) (A q) true o)
        (outsideUpOptional L X true) s *
      ∏ o : answer,
        (marginal (Sf := ConstructionKinds linked answer) (A s) false o) ^ z.vec o := by
  unfold softLikelihood
  rw [Fintype.prod_sigma, Fintype.prod_bool]
  change (∏ o : linked, marginal (A s) true o ^ outsideUpOptional L X true o) *
      (∏ o : answer, marginal (A s) false o ^ outsideUpOptional L X false o) = _
  congr 1
  apply Finset.prod_congr rfl
  intro o _
  rw [hz o]

/-- Optional receipts change no lower run and add no lower steps. -/
theorem operatorAnswerReceipt_totalSteps {S₁ answer : Type}
    [Fintype S₁] [Fintype answer] (lower : Level S₁) (e₀ : Belief answer)
    {c : (lower.withOutsideOptional e₀).State}
    {h : HandedDown (S₁ × Option answer)}
    (r : (lower.withOutsideOptional e₀).Run c h) :
    (lower.withOutsideOptional e₀).totalSteps r = lower.totalSteps r.1 :=
  Level.withOutsideOptional_totalSteps lower e₀ r

/-! ## Fuel and request evidence -/

/-- Adding the returned classification does not alter recorded stops, hence
the existing nested fuel bound applies verbatim. -/
theorem returnedActionStepCount_le
    {p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁}
    {actionTest constructionTest η₁ η₂ hη₁ hη₂}
    (R : StoppedThreeLevelRun p actionTest constructionTest η₁ η₂ hη₁ hη₂) :
    stoppedActionStepCount R ≤ (T₃ + 1) * (T₂ + 1) * T₁ :=
  stoppedActionStepCount_le R

/-- A single return-aware action run consumes no more than its planned
horizon; early return can only reduce the consumed steps. -/
theorem returnStoppedRun_stop_le {S O U : Type u} {T : ℕ}
    [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {x : Trial S O U T}
    {test : (S → ℝ) → Prop} {isReturn : U → Prop}
    (r : ReturnStoppedRun x test isReturn) : r.halt.stop ≤ T := r.halt.stop_le

/-- Profile-native evidence carried by a return.  The lifecycle adapter maps
`hole` and `consideredUnits` to its `OperatorReturnValid` request; importing
that request type here would invert the AIF/profile-to-lifecycle dependency. -/
structure DeepReturnRecord (Hole : Type) where
  hole : Hole
  consideredUnits : List (Finset I)
  considered_nonempty : consideredUnits ≠ []

/-- The dependency-facing obligation for an adapter into a lifecycle request.
The profile keeps the request type abstract, but requires that the adapter
preserve both the concerned hole and the nonempty list of considered units,
and establish the lifecycle validity predicate. -/
structure DeepReturnAdapter (Hole Request : Type) where
  toEnvelope : DeepReturnRecord (I := I) Hole → Hole × Request
  requestUnits : Request → List (Finset I)
  valid : Hole → Request → Prop
  maps_hole : ∀ r, (toEnvelope r).1 = r.hole
  maps_considered : ∀ r, requestUnits (toEnvelope r).2 = r.consideredUnits
  request_valid : ∀ r, valid r.hole (toEnvelope r).2

def DeepReturnConnectsToLifecycleStatement : Prop :=
  ∀ (Hole Request : Type) (a : DeepReturnAdapter (I := I) Hole Request)
    (r : DeepReturnRecord (I := I) Hole),
    (a.toEnvelope r).1 = r.hole ∧
      a.requestUnits (a.toEnvelope r).2 = r.consideredUnits ∧
      a.valid r.hole (a.toEnvelope r).2

theorem deepReturnConnectsToLifecycle :
    DeepReturnConnectsToLifecycleStatement (I := I) := by
  intro Hole Request a r
  exact ⟨a.maps_hole r, a.maps_considered r, a.request_valid r⟩

end ActiveInferenceProfileDeep
end DarkTower.WarMachine
