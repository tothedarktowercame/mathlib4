import DarkTower.AIF.TermsRemaining
import DarkTower.WarMachine.R1DeepTemporal
import DarkTower.WarMachine.R15TemporalHierarchy

/-!
# Hierarchical-model relations

Parr, Pezzulo and Friston (2022) say: “this generative model includes variables
that evolve at different timescales: slower for higher levels and faster for
lower levels” (`refs/parr2022.txt:7484-7488`), and: “the outcomes it generates
are not directly observed. Instead, they form empirical priors for the lower
level, which generates observable outcomes” (`refs/parr2022.txt:7551-7555`).

Friston et al. (2017) identify “hierarchical models with deep temporal
structure” as a principal extension of the shallow model
(`refs/friston2017.txt:1553-1557`). The more explicit outcome-to-lower-prior
passage available in the checked corpus is the Parr passage above.

`AIF.TwoLevelModel` carries an upper forward model, a lower forward model
selected by each upper outcome, and a positive lower trial length. It does not
separately store an upper belief: that belief is the upper model's `q₀`.

`R1DeepTemporal.SlowBelief` is exactly a finite belief carrier and maps
losslessly to the type of that upper initial belief, but it does not supply an
upper transition/likelihood, any lower model, the outcome-to-lower link, or a
trial length. `R15TemporalHierarchy.SlowState` is instead a list of per-policy
Beta habit counts. Its `advance` relates a witnessed fast outcome to the next
count state; it supplies none of the four model ingredients above.
-/

namespace DarkTower.AIF.HierarchyRelations

open DarkTower.WarMachine
open DarkTower.WarMachine.R1DeepTemporal
open DarkTower.WarMachine.R15TemporalHierarchy

noncomputable section

/-! ## R1 slow belief: lossless relation to the upper-belief component -/

private theorem belief_eq_of_p_eq {S : Type*} [Fintype S]
    (first second : AIF.Belief S) (h : first.p = second.p) : first = second := by
  cases first with
  | mk firstP firstNonneg firstSum =>
    cases second with
    | mk secondP secondNonneg secondSum =>
      dsimp at h
      subst secondP
      rfl

/-- Regard R1's slow rung belief as the census belief type used for a forward
model's initial state. No probability mass is changed or dropped. -/
def slowBeliefAsBelief (s : SlowBelief) : AIF.Belief BenefitBelief.Rung :=
  ⟨s.p, s.nonneg, s.sum_one⟩

theorem slowBeliefAsBelief_value (s : SlowBelief) (k : BenefitBelief.Rung) :
    (slowBeliefAsBelief s).p k = s.p k := rfl

/-- The component adapter is lossless: equality after adapting implies
equality of the source slow beliefs. -/
theorem slowBeliefAsBelief_injective : Function.Injective slowBeliefAsBelief := by
  intro first second equal
  have hp : first.p = second.p := congrArg (fun belief => belief.p) equal
  cases first with
  | mk firstP firstNonneg firstSum =>
    cases second with
    | mk secondP secondNonneg secondSum =>
      dsimp at hp
      subst secondP
      rfl

/-- Matching an actual census upper model means matching its initial belief;
the slow belief alone does not determine the rest of that model. -/
theorem slowBelief_matches_upper_iff
    {O₂ U₂ S₁ O₁ U₁ : Type*}
    [Fintype O₂] [DecidableEq O₂] [Fintype S₁] [DecidableEq S₁]
    [Fintype O₁] [DecidableEq O₁]
    (s : SlowBelief)
    (H : TwoLevelModel BenefitBelief.Rung O₂ U₂ S₁ O₁ U₁) :
    slowBeliefAsBelief s = initialBeliefAsBelief H.upper ↔ s.p = H.upper.q₀ := by
  constructor
  · intro h
    exact congrArg (fun belief => belief.p) h
  · intro h
    exact belief_eq_of_p_eq _ _ h

/-! ## R15 slow state: habit counts, not a two-level generative model -/

/-- A concrete fast success changes only the named policy's fresh `(1,1)`
counts to `(2,1)`. This is the slow/fast relation the carrier actually states. -/
theorem empty_slow_state_one_success :
    countsFor
      (advance ([] : SlowState Bool)
        { policy := false, witnessed := true, succeeded := true }) false =
      { alpha := 2, beta := 1 } := by
  decide

/-- The list carrier retains entry order even though `countsFor` observes the
same policy counts. This extra representation fact has no census component. -/
theorem slow_state_order_witness :
    ([(false, { alpha := 2, beta := 1 }), (true, { alpha := 1, beta := 2 })] :
        SlowState Bool) ≠
      [(true, { alpha := 1, beta := 2 }), (false, { alpha := 2, beta := 1 })] ∧
    (∀ key,
      countsFor
          ([(false, { alpha := 2, beta := 1 }), (true, { alpha := 1, beta := 2 })] :
            SlowState Bool) key =
        countsFor
          ([(true, { alpha := 1, beta := 2 }), (false, { alpha := 2, beta := 1 })] :
            SlowState Bool) key) := by
  constructor
  · decide
  · intro key
    cases key <;> decide

end
end DarkTower.AIF.HierarchyRelations

#print axioms DarkTower.AIF.HierarchyRelations.slowBeliefAsBelief_injective
#print axioms DarkTower.AIF.HierarchyRelations.slowBelief_matches_upper_iff
#print axioms DarkTower.AIF.HierarchyRelations.empty_slow_state_one_success
#print axioms DarkTower.AIF.HierarchyRelations.slow_state_order_witness
