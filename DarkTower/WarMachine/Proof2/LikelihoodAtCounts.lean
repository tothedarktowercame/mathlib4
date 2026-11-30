import DarkTower.WarMachine.Holes
import DarkTower.WarMachine.LikelihoodPrecision
import DarkTower.WarMachine.Proof2.KernelAtCounts

/-!
# Likelihood terms at the counted kernel

The machine's likelihood is not a free model argument here. Both ambiguity and the
categorical precision update receive `TokenObservation.tokenLikelihood k.rates`, where `k`
is constructed by `KernelAtCounts.machineKernel` from adjudication records. A refused
kernel returns its own `KernelAbsence`; no likelihood is substituted.

The ambiguity equation is Da Costa et al. 2020, eqs. 45--48: `E_Q(s|pi)[H[P(o|s)]]`, as
recorded by the equation registry. The precision update is Parr, Pezzulo and Friston 2022,
eq. B.19, using the precision-weighted likelihood from eq. B.18.
-/

namespace DarkTower.WarMachine.Proof2.LikelihoodAtCounts

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.LikelihoodPrecision
open DarkTower.WarMachine.TokenObservation
open DarkTower.WarMachine.Proof2.AdjudicationCounts
open DarkTower.WarMachine.Proof2.KernelAtCounts

noncomputable section

variable {κ V PolicyIndex : Type*} [DecidableEq κ] [Fintype V] [DecidableEq V]

/-- The counted token likelihood as the finite-support kernel required by `Holes.ambiguity`. -/
def countedObservationKernel (k : CountedKernel V) :
    observationKernel (Finset V) (Finset V) where
  support _ := Finset.univ.toList
  mass := tokenLikelihood k.rates
  nonnegative := fun s o => tokenLikelihood_nonneg k.rates s o
  normalised := fun s => by
    simpa using tokenLikelihood_colsum k.rates s
  support_nodup := fun _ => Finset.nodup_toList Finset.univ
  mass_eq_zero_of_not_mem := fun _ o h => by simp at h

/-- Ambiguity at the likelihood counted from adjudication records. -/
def machineAmbiguity (records : List (Record κ V)) (classOf : V → κ)
    (kindOf : κ → ClassKind) (predictedState : ProbabilityKernel PolicyIndex (Finset V))
    (π : PolicyIndex) : Except (KernelAbsence V) ℝ :=
  match machineKernel records classOf kindOf with
  | .error a => .error a
  | .ok k => .ok (ambiguity predictedState (countedObservationKernel k) π)

/-- On the ok arm, ambiguity is exactly the ambiguity of the counted likelihood. -/
theorem machineAmbiguity_eq (records : List (Record κ V)) (classOf : V → κ)
    (kindOf : κ → ClassKind) (predictedState : ProbabilityKernel PolicyIndex (Finset V))
    (π : PolicyIndex) (x : ℝ)
    (h : machineAmbiguity records classOf kindOf predictedState π = .ok x) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      ambiguity predictedState (countedObservationKernel k) π = x := by
  unfold machineAmbiguity at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk] at h
    exact ⟨k, rfl, Except.ok.inj h⟩

/-- A refused counted kernel is the refusal returned by ambiguity. -/
theorem machineAmbiguity_absentKernel (records : List (Record κ V)) (classOf : V → κ)
    (kindOf : κ → ClassKind) (predictedState : ProbabilityKernel PolicyIndex (Finset V))
    (π : PolicyIndex) (a : KernelAbsence V)
    (h : machineKernel records classOf kindOf = .error a) :
    machineAmbiguity records classOf kindOf predictedState π = .error a := by
  simp [machineAmbiguity, h]

/-- The binding is explicit: every entropy row uses `tokenLikelihood k.rates`. -/
theorem machineAmbiguity_uses_countedLikelihood (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (predictedState : ProbabilityKernel PolicyIndex (Finset V)) (π : PolicyIndex)
    (k : CountedKernel V) (h : machineKernel records classOf kindOf = .ok k) :
    machineAmbiguity records classOf kindOf predictedState π =
      .ok ((predictedState.support π).map (fun s =>
        predictedState.mass π s *
          (-((Finset.univ.toList.map (fun o =>
            tokenLikelihood k.rates s o * Real.log (tokenLikelihood k.rates s o))).sum)))).sum := by
  simp [machineAmbiguity, h, ambiguity, observationEntropy, countedObservationKernel]

/-- The categorical likelihood-precision posterior at the counted likelihood. -/
def machineBetaPosterior (records : List (Record κ V)) (classOf : V → κ)
    (kindOf : κ → ClassKind) (prior : PrecisionPrior) {T : ℕ}
    (trial : Fin T → ((Finset V → ℝ) × (Finset V → ℝ))) (ζ : ℝ) :
    Except (KernelAbsence V) ℝ :=
  match machineKernel records classOf kindOf with
  | .error a => .error a
  | .ok k => .ok (betaPosterior prior (tokenLikelihood k.rates) trial ζ)

/-- On the ok arm, the precision update is exactly `betaPosterior` at the counted likelihood. -/
theorem machineBetaPosterior_eq (records : List (Record κ V)) (classOf : V → κ)
    (kindOf : κ → ClassKind) (prior : PrecisionPrior) {T : ℕ}
    (trial : Fin T → ((Finset V → ℝ) × (Finset V → ℝ))) (ζ x : ℝ)
    (h : machineBetaPosterior records classOf kindOf prior trial ζ = .ok x) :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      betaPosterior prior (tokenLikelihood k.rates) trial ζ = x := by
  unfold machineBetaPosterior at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk] at h
    exact ⟨k, rfl, Except.ok.inj h⟩

/-- A refused counted kernel is the refusal returned by the precision update. -/
theorem machineBetaPosterior_absentKernel (records : List (Record κ V)) (classOf : V → κ)
    (kindOf : κ → ClassKind) (prior : PrecisionPrior) {T : ℕ}
    (trial : Fin T → ((Finset V → ℝ) × (Finset V → ℝ))) (ζ : ℝ)
    (a : KernelAbsence V) (h : machineKernel records classOf kindOf = .error a) :
    machineBetaPosterior records classOf kindOf prior trial ζ = .error a := by
  simp [machineBetaPosterior, h]

/-- The binding is explicit in the B.19 equation: both `A_zeta` and `ln A` use the
counted `tokenLikelihood k.rates`. -/
theorem machineBetaPosterior_uses_countedLikelihood (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind) (prior : PrecisionPrior) {T : ℕ}
    (trial : Fin T → ((Finset V → ℝ) × (Finset V → ℝ))) (ζ : ℝ)
    (k : CountedKernel V) (h : machineKernel records classOf kindOf = .ok k) :
    machineBetaPosterior records classOf kindOf prior trial ζ = .ok
      (prior.beta + ∑ τ : Fin T, ∑ o : Finset V, ∑ s : Finset V,
        ((∑ s' : Finset V, precisionLikelihood ζ (tokenLikelihood k.rates) s' o *
            (trial τ).2 s') - (trial τ).1 o) *
          Real.log (tokenLikelihood k.rates s o) * (trial τ).2 s) := by
  simp [machineBetaPosterior, h, betaPosterior]

end

#print axioms countedObservationKernel
#print axioms machineAmbiguity
#print axioms machineAmbiguity_eq
#print axioms machineAmbiguity_absentKernel
#print axioms machineAmbiguity_uses_countedLikelihood
#print axioms machineBetaPosterior
#print axioms machineBetaPosterior_eq
#print axioms machineBetaPosterior_absentKernel
#print axioms machineBetaPosterior_uses_countedLikelihood

end DarkTower.WarMachine.Proof2.LikelihoodAtCounts
