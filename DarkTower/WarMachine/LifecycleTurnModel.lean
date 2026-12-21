import DarkTower.WarMachine.LifecycleTurn

/-! # The first-slice lifecycle generative model

One generic turn is enough for one bounded attempt, so the horizon is one.
Preferences remain an adapter parameter and fuel remains outside this model.
-/

namespace DarkTower.WarMachine.LifecycleTurnModel

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.PolicyRollout

abbrev SliceState := ClaimTruth × Probe
abbrev SliceObservation := Option ObservationValue × CostBucket

inductive SliceAction where
  | attempt
  | returnToOperator
  deriving DecidableEq, Repr, Fintype

/-- The first-slice projection forgets the residual id and question, but is
onto both actions of the generic model. -/
def sliceAction : LifecycleAction → SliceAction
  | .attemptFill _ => .attempt
  | .returnToOperator _ _ => .returnToOperator

theorem sliceAction_surjective : Function.Surjective sliceAction := by
  intro action
  cases action with
  | attempt => exact ⟨.attemptFill "residual", rfl⟩
  | returnToOperator => exact ⟨.returnToOperator "residual"
      ⟨"question", "hash", [⟨0, 1⟩], .operatorReserved⟩, rfl⟩

/-- Operator-owned preferences. This is where preference for low cost and for
a decisive observation will be expressed; this module chooses no values. -/
structure DeclaredPreference where
  owner : Identity
  mass : Nat → SliceObservation → ℝ
  nonneg : ∀ step observation, 0 ≤ mass step observation

def likelihood (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
    (state : SliceState) (observation : SliceObservation) : ℝ :=
  adapterLikelihood instrument attemptCostMass returnCostMass
    state.1 state.2 observation.1 observation.2

def transition (action : SliceAction) (state next : SliceState) : ℝ :=
  if next = (state.1, match action with
      | .attempt => .probed | .returnToOperator => .notProbed)
  then 1 else 0

def initial (belief : ℚ) : SliceState → ℝ
  | (.holds, .notProbed) => belief
  | (.fails, .notProbed) => 1 - belief
  | (_, .probed) => 0

theorem transition_rowsum (action : SliceAction) (state : SliceState) :
    ∑ next, transition action state next = 1 := by
  simp [transition]

theorem initial_nonneg (belief : ℚ) (belief_nonneg : 0 ≤ belief)
    (belief_le_one : belief ≤ 1) (state : SliceState) : 0 ≤ initial belief state := by
  rcases state with ⟨truth, probe⟩
  have hb : (0 : ℝ) ≤ belief := by exact_mod_cast belief_nonneg
  have hs : (0 : ℝ) ≤ 1 - belief := by exact_mod_cast sub_nonneg.mpr belief_le_one
  cases truth <;> cases probe <;> simp [initial, hb, hs]

theorem initial_sum (belief : ℚ) : ∑ state, initial belief state = 1 := by
  have hs : (Finset.univ : Finset SliceState) =
      {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} := by decide
  rw [hs]
  simp [initial]

theorem likelihood_nonneg (instrument : Instrument)
    (attemptCostMass returnCostMass : CostBucket → ℚ)
    (ha : ∀ cost, 0 ≤ attemptCostMass cost) (hr : ∀ cost, 0 ≤ returnCostMass cost)
    (state : SliceState) (observation : SliceObservation) :
    0 ≤ likelihood instrument attemptCostMass returnCostMass state observation := by
  have hp : (0 : ℝ) ≤ instrument.reliability.probability := by
    exact_mod_cast le_trans (by norm_num : (0:ℚ) ≤ 1/2) instrument.reliability.informative.le
  have h1 : (instrument.reliability.probability : ℝ) ≤ 1 := by
    exact_mod_cast instrument.reliability.atMostOne
  have hcomp : (0 : ℝ) ≤ 1 - instrument.reliability.probability := sub_nonneg.mpr h1
  have haR : ∀ cost, (0 : ℝ) ≤ attemptCostMass cost := by
    intro cost; exact_mod_cast ha cost
  have hrR : ∀ cost, (0 : ℝ) ≤ returnCostMass cost := by
    intro cost; exact_mod_cast hr cost
  rcases state with ⟨truth, probe⟩
  rcases observation with ⟨value, cost⟩
  cases probe with
  | probed =>
      cases value with
      | none => simp [likelihood, adapterLikelihood]
      | some value =>
          cases truth <;> cases value <;> simp only [likelihood, adapterLikelihood,
            instrumentLikelihood] <;>
            first | exact mul_nonneg hp (haR cost) |
                    exact mul_nonneg hcomp (haR cost)
  | notProbed =>
      cases value <;> simp [likelihood, adapterLikelihood, hrR cost]

/-- P1a: a probed row is the normalized instrument/cost product. -/
theorem likelihood_rowsum_probed (instrument : Instrument)
    (attemptCostMass returnCostMass : CostBucket → ℚ)
    (attemptCostMass_sum : ∑ cost, attemptCostMass cost = 1) (truth : ClaimTruth) :
    ∑ observation, likelihood instrument attemptCostMass returnCostMass
      (truth, .probed) observation = 1 := by
  have hc : ∑ cost, (attemptCostMass cost : ℝ) = 1 := by exact_mod_cast attemptCostMass_sum
  rw [Fintype.sum_prod_type]
  have hv : (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} := by decide
  rw [hv]
  simp [likelihood, adapterLikelihood, instrumentLikelihood, ← Finset.mul_sum, hc]
  cases truth <;> ring

/-- P1b: a not-probed row reports `none` with the normalized return cost. -/
theorem likelihood_rowsum_notProbed (instrument : Instrument)
    (attemptCostMass returnCostMass : CostBucket → ℚ)
    (returnCostMass_sum : ∑ cost, returnCostMass cost = 1) (truth : ClaimTruth) :
    ∑ observation, likelihood instrument attemptCostMass returnCostMass
      (truth, .notProbed) observation = 1 := by
  have hc : ∑ cost, (returnCostMass cost : ℝ) = 1 := by exact_mod_cast returnCostMass_sum
  rw [Fintype.sum_prod_type]
  have hv : (Finset.univ : Finset (Option ObservationValue)) =
      {none, some .passingWitness, some .recordedMismatch} := by decide
  rw [hv]
  simp [likelihood, adapterLikelihood, hc]

/-- The observation distribution one step after an action. -/
def predictedObservation (instrument : Instrument)
    (attemptCostMass returnCostMass : CostBucket → ℚ)
    (action : SliceAction) (state : SliceState) (observation : SliceObservation) : ℝ :=
  ∑ next, transition action state next *
    likelihood instrument attemptCostMass returnCostMass next observation

theorem predicted_none_after_attempt (instrument : Instrument)
    (attemptCostMass returnCostMass : CostBucket → ℚ) (state : SliceState) :
    ∑ cost, predictedObservation instrument attemptCostMass returnCostMass
      .attempt state (none, cost) = 0 := by
  simp [predictedObservation, transition, likelihood, adapterLikelihood]

theorem predicted_none_after_returnToOperator (instrument : Instrument)
    (attemptCostMass returnCostMass : CostBucket → ℚ)
    (returnCostMass_sum : ∑ cost, returnCostMass cost = 1) (state : SliceState) :
    ∑ cost, predictedObservation instrument attemptCostMass returnCostMass
      .returnToOperator state (none, cost) = 1 := by
  have hc : ∑ cost, (returnCostMass cost : ℝ) = 1 := by exact_mod_cast returnCostMass_sum
  simp [predictedObservation, transition, likelihood, adapterLikelihood, hc]

/-- The two actions predict different observation distributions: their `none`
marginals are respectively zero and one. -/
theorem predicted_observation_distributions_differ (instrument : Instrument)
    (attemptCostMass returnCostMass : CostBucket → ℚ)
    (returnCostMass_sum : ∑ cost, returnCostMass cost = 1) (state : SliceState) :
    (fun observation => predictedObservation instrument attemptCostMass returnCostMass
      .attempt state observation) ≠
    (fun observation => predictedObservation instrument attemptCostMass returnCostMass
      .returnToOperator state observation) := by
  intro equal
  have sums := congrArg (fun distribution : SliceObservation → ℝ =>
    ∑ cost, distribution (none, cost)) equal
  rw [predicted_none_after_attempt, predicted_none_after_returnToOperator
    instrument attemptCostMass returnCostMass returnCostMass_sum state] at sums
  norm_num at sums

def forwardModel (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
    (attemptCostMass_nonneg : ∀ cost, 0 ≤ attemptCostMass cost)
    (attemptCostMass_sum : ∑ cost, attemptCostMass cost = 1)
    (returnCostMass_nonneg : ∀ cost, 0 ≤ returnCostMass cost)
    (returnCostMass_sum : ∑ cost, returnCostMass cost = 1)
    (belief : ℚ) (belief_nonneg : 0 ≤ belief) (belief_le_one : belief ≤ 1) :
    ForwardModel SliceState SliceObservation SliceAction where
  B := transition
  B_nonneg := by intro action state next; simp [transition]; positivity
  B_rowsum := transition_rowsum
  A := likelihood instrument attemptCostMass returnCostMass
  A_nonneg := likelihood_nonneg instrument attemptCostMass returnCostMass
    attemptCostMass_nonneg returnCostMass_nonneg
  A_colsum := fun state => match state with
    | (truth, .probed) => likelihood_rowsum_probed instrument attemptCostMass returnCostMass
        attemptCostMass_sum truth
    | (truth, .notProbed) => likelihood_rowsum_notProbed instrument attemptCostMass returnCostMass
        returnCostMass_sum truth
  q₀ := initial belief
  q₀_nonneg := initial_nonneg belief belief_nonneg belief_le_one
  q₀_sum := initial_sum belief

def generativeModel (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
    (attemptCostMass_nonneg : ∀ cost, 0 ≤ attemptCostMass cost)
    (attemptCostMass_sum : ∑ cost, attemptCostMass cost = 1)
    (returnCostMass_nonneg : ∀ cost, 0 ≤ returnCostMass cost)
    (returnCostMass_sum : ∑ cost, returnCostMass cost = 1)
    (belief : ℚ) (belief_nonneg : 0 ≤ belief) (belief_le_one : belief ≤ 1)
    (preference : DeclaredPreference) :
    GenerativeModel SliceState SliceObservation SliceAction 1 where
  model := forwardModel instrument attemptCostMass returnCostMass
    attemptCostMass_nonneg attemptCostMass_sum returnCostMass_nonneg returnCostMass_sum
    belief belief_nonneg belief_le_one
  C := ⟨preference.mass, preference.nonneg⟩
  E := Habit.uniform _

/-- The one-step trial uses neutral uniform habit and prior temperature one. -/
def trial (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
    (attemptCostMass_nonneg : ∀ cost, 0 ≤ attemptCostMass cost)
    (attemptCostMass_sum : ∑ cost, attemptCostMass cost = 1)
    (returnCostMass_nonneg : ∀ cost, 0 ≤ returnCostMass cost)
    (returnCostMass_sum : ∑ cost, returnCostMass cost = 1)
    (belief : ℚ) (belief_nonneg : 0 ≤ belief) (belief_le_one : belief ≤ 1)
    (preference : DeclaredPreference) :
    Trial SliceState SliceObservation SliceAction 1 where
  gen := generativeModel instrument attemptCostMass returnCostMass
    attemptCostMass_nonneg attemptCostMass_sum returnCostMass_nonneg returnCostMass_sum
    belief belief_nonneg belief_le_one preference
  betaPrior := ⟨1, by norm_num⟩
  horizon_pos := by norm_num

def carriers (instrument : Instrument) (attemptCostMass returnCostMass : CostBucket → ℚ)
    (attemptCostMass_nonneg : ∀ cost, 0 ≤ attemptCostMass cost)
    (attemptCostMass_sum : ∑ cost, attemptCostMass cost = 1)
    (returnCostMass_nonneg : ∀ cost, 0 ≤ returnCostMass cost)
    (returnCostMass_sum : ∑ cost, returnCostMass cost = 1)
    (belief : ℚ) (belief_nonneg : 0 ≤ belief) (belief_le_one : belief ≤ 1)
    (preference : DeclaredPreference) :
    LifecycleTurnCarriers SliceState SliceAction SliceObservation 1 where
  truthState := Prod.mk
  truthState_injective := Function.injective_id
  actionOf := sliceAction
  observedOf := Prod.mk
  observedOf_injective := Function.injective_id
  attemptCostMass := attemptCostMass
  attemptCostMass_nonneg := attemptCostMass_nonneg
  attemptCostMass_sum := attemptCostMass_sum
  returnCostMass := returnCostMass
  returnCostMass_nonneg := returnCostMass_nonneg
  returnCostMass_sum := returnCostMass_sum
  trial := trial instrument attemptCostMass returnCostMass
    attemptCostMass_nonneg attemptCostMass_sum returnCostMass_nonneg returnCostMass_sum
    belief belief_nonneg belief_le_one preference

/-- P2. This is definitional: its content is that `A` above was defined from
the instrument likelihood and declared cost mass, rather than supplied freely. -/
theorem carriers_likelihood_correspondence (instrument : Instrument)
    (attemptCostMass returnCostMass : CostBucket → ℚ)
    (attemptCostMass_nonneg : ∀ cost, 0 ≤ attemptCostMass cost)
    (attemptCostMass_sum : ∑ cost, attemptCostMass cost = 1)
    (returnCostMass_nonneg : ∀ cost, 0 ≤ returnCostMass cost)
    (returnCostMass_sum : ∑ cost, returnCostMass cost = 1)
    (belief : ℚ) (belief_nonneg : 0 ≤ belief) (belief_le_one : belief ≤ 1)
    (preference : DeclaredPreference) :
    InstrumentLikelihoodCorrespondence
      (carriers instrument attemptCostMass returnCostMass
        attemptCostMass_nonneg attemptCostMass_sum returnCostMass_nonneg returnCostMass_sum
        belief belief_nonneg belief_le_one preference) instrument := by
  intro truth probe value cost
  rfl

/-- P3a: below perfect reliability, either value remains possible under either truth. -/
theorem instrumentLikelihood_positive_of_lt_one (instrument : Instrument)
    (less_than_one : instrument.reliability.probability < 1)
    (truth : ClaimTruth) (value : ObservationValue) :
    0 < instrumentLikelihood instrument truth value := by
  cases truth <;> cases value <;> simp [instrumentLikelihood]
  · have hp : (0 : ℚ) < instrument.reliability.probability :=
      lt_trans (by norm_num) instrument.reliability.informative
    exact_mod_cast hp
  · exact_mod_cast less_than_one
  · exact_mod_cast less_than_one
  · have hp : (0 : ℚ) < instrument.reliability.probability :=
      lt_trans (by norm_num) instrument.reliability.informative
    exact_mod_cast hp

/-- P3b: reliability one makes the value a deterministic report of claim truth. -/
theorem instrumentLikelihood_deterministic_of_eq_one (instrument : Instrument)
    (perfect : instrument.reliability.probability = 1) :
    instrumentLikelihood instrument .holds .passingWitness = 1 ∧
    instrumentLikelihood instrument .holds .recordedMismatch = 0 ∧
    instrumentLikelihood instrument .fails .passingWitness = 0 ∧
    instrumentLikelihood instrument .fails .recordedMismatch = 1 := by
  simp [instrumentLikelihood, perfect]

end DarkTower.WarMachine.LifecycleTurnModel
