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

abbrev SliceObservation := ObservationValue × CostBucket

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
  | returnToOperator => exact ⟨.returnToOperator "residual" "question", rfl⟩

/-- Operator-owned preferences. This is where preference for low cost and for
a decisive observation will be expressed; this module chooses no values. -/
structure DeclaredPreference where
  owner : Identity
  mass : Nat → SliceObservation → ℝ
  nonneg : ∀ step observation, 0 ≤ mass step observation

def likelihood (instrument : Instrument) (costMass : CostBucket → ℚ)
    (truth : ClaimTruth) (observation : SliceObservation) : ℝ :=
  instrumentLikelihood instrument truth observation.1 * costMass observation.2

def transition (_action : SliceAction) (truth next : ClaimTruth) : ℝ :=
  if truth = next then 1 else 0

def initial (belief : ℚ) : ClaimTruth → ℝ
  | .holds => belief
  | .fails => 1 - belief

/-- P1: instrument and cost masses form a normalized joint likelihood. -/
theorem likelihood_rowsum (instrument : Instrument) (costMass : CostBucket → ℚ)
    (costMass_nonneg : ∀ cost, 0 ≤ costMass cost)
    (costMass_sum : ∑ cost, costMass cost = 1) (truth : ClaimTruth) :
    ∑ observation : SliceObservation, likelihood instrument costMass truth observation = 1 := by
  have hc : ∑ cost, (costMass cost : ℝ) = 1 := by exact_mod_cast costMass_sum
  have hv : (Finset.univ : Finset ObservationValue) =
      {.passingWitness, .recordedMismatch} := by decide
  rw [Fintype.sum_prod_type]
  calc
    ∑ value, ∑ cost, instrumentLikelihood instrument truth value * (costMass cost : ℝ) =
        ∑ value, instrumentLikelihood instrument truth value *
          (∑ cost, (costMass cost : ℝ)) := by
            apply Finset.sum_congr rfl
            intro value _
            rw [Finset.mul_sum]
    _ = ∑ value, instrumentLikelihood instrument truth value := by rw [hc]; simp
  rw [hv]
  cases truth <;> simp [likelihood, instrumentLikelihood]

def forwardModel (instrument : Instrument) (costMass : CostBucket → ℚ)
    (costMass_nonneg : ∀ cost, 0 ≤ costMass cost)
    (costMass_sum : ∑ cost, costMass cost = 1)
    (belief : ℚ) (belief_nonneg : 0 ≤ belief) (belief_le_one : belief ≤ 1) :
    ForwardModel ClaimTruth SliceObservation SliceAction where
  B := transition
  B_nonneg := by intro action truth next; simp [transition]; positivity
  B_rowsum := by intro action truth; cases truth <;> simp [transition]
  A := likelihood instrument costMass
  A_nonneg := by
    intro truth observation
    apply mul_nonneg
    · have hp : (0 : ℚ) ≤ instrument.reliability.probability :=
        le_trans (by norm_num) instrument.reliability.informative.le
      have hp' : (0 : ℝ) ≤ instrument.reliability.probability := by exact_mod_cast hp
      have h1 : (instrument.reliability.probability : ℝ) ≤ 1 := by
        exact_mod_cast instrument.reliability.atMostOne
      cases truth <;> cases observation.1 <;> simp [instrumentLikelihood, hp', h1]
    · exact_mod_cast costMass_nonneg observation.2
  A_colsum := likelihood_rowsum instrument costMass costMass_nonneg costMass_sum
  q₀ := initial belief
  q₀_nonneg := by
    intro truth
    cases truth with
    | holds => simpa [initial] using (show (0 : ℝ) ≤ belief by exact_mod_cast belief_nonneg)
    | fails => simpa [initial] using
        (show (0 : ℝ) ≤ 1 - belief by exact_mod_cast sub_nonneg.mpr belief_le_one)
  q₀_sum := by
    have hs : (Finset.univ : Finset ClaimTruth) = {.holds, .fails} := by decide
    rw [hs]
    simp [initial]

def generativeModel (instrument : Instrument) (costMass : CostBucket → ℚ)
    (costMass_nonneg : ∀ cost, 0 ≤ costMass cost)
    (costMass_sum : ∑ cost, costMass cost = 1)
    (belief : ℚ) (belief_nonneg : 0 ≤ belief) (belief_le_one : belief ≤ 1)
    (preference : DeclaredPreference) :
    GenerativeModel ClaimTruth SliceObservation SliceAction 1 where
  model := forwardModel instrument costMass costMass_nonneg costMass_sum
    belief belief_nonneg belief_le_one
  C := ⟨preference.mass, preference.nonneg⟩
  E := Habit.uniform _

/-- The one-step trial uses neutral uniform habit and prior temperature one. -/
def trial (instrument : Instrument) (costMass : CostBucket → ℚ)
    (costMass_nonneg : ∀ cost, 0 ≤ costMass cost)
    (costMass_sum : ∑ cost, costMass cost = 1)
    (belief : ℚ) (belief_nonneg : 0 ≤ belief) (belief_le_one : belief ≤ 1)
    (preference : DeclaredPreference) :
    Trial ClaimTruth SliceObservation SliceAction 1 where
  gen := generativeModel instrument costMass costMass_nonneg costMass_sum
    belief belief_nonneg belief_le_one preference
  betaPrior := ⟨1, by norm_num⟩
  horizon_pos := by norm_num

def carriers (instrument : Instrument) (costMass : CostBucket → ℚ)
    (costMass_nonneg : ∀ cost, 0 ≤ costMass cost)
    (costMass_sum : ∑ cost, costMass cost = 1)
    (belief : ℚ) (belief_nonneg : 0 ≤ belief) (belief_le_one : belief ≤ 1)
    (preference : DeclaredPreference) :
    LifecycleTurnCarriers ClaimTruth SliceAction SliceObservation 1 where
  truthState := id
  truthState_injective := Function.injective_id
  actionOf := sliceAction
  observedOf := Prod.mk
  observedOf_injective := Function.injective_id
  costMass := costMass
  costMass_nonneg := costMass_nonneg
  costMass_sum := costMass_sum
  trial := trial instrument costMass costMass_nonneg costMass_sum
    belief belief_nonneg belief_le_one preference

/-- P2. This is definitional: its content is that `A` above was defined from
the instrument likelihood and declared cost mass, rather than supplied freely. -/
theorem carriers_likelihood_correspondence (instrument : Instrument)
    (costMass : CostBucket → ℚ) (costMass_nonneg : ∀ cost, 0 ≤ costMass cost)
    (costMass_sum : ∑ cost, costMass cost = 1)
    (belief : ℚ) (belief_nonneg : 0 ≤ belief) (belief_le_one : belief ≤ 1)
    (preference : DeclaredPreference) :
    InstrumentLikelihoodCorrespondence
      (carriers instrument costMass costMass_nonneg costMass_sum
        belief belief_nonneg belief_le_one preference) instrument := by
  intro truth value cost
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
