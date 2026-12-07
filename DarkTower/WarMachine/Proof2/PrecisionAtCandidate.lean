import DarkTower.WarMachine.Proof2.LikelihoodAtCounts
import DarkTower.WarMachine.Proof2.TrialAtCandidate

/-!
# Likelihood precision at the machine's own trial

Parr et al. 2022 defines `Q(s_τ | π) = Cat(s^π_τ)` as the time-factorised
belief about the hidden state (`refs/parr2022.txt:12528-12540`).  Equations
B.4--B.5 optimize that belief using the observed one-hot `o_τ`; the text calls
the result "posterior beliefs" (`refs/parr2022.txt:12560-12608`).  Thus the
`s_τ` in the likelihood-precision update is the posterior after seeing `o_τ`,
not the prediction before it.  This is the belief paired with `obs τ` by
`TrialAtCandidate`.

Equation B.19 obtains the likelihood-precision rate update from
`Σ_τ (o^ζ_τ - o_τ) · ln A` weighted by `s_τ`
(`refs/parr2022.txt:12799-12814`; the extracted text's lines 12819-12830 are
the subsequent gradient descent, equation B.20).  This module supplies both
`A` and the complete trial from the machine: `A` is the counted token
likelihood, and trial entry `τ` is the one-hot realised observation paired
with the candidate-model posterior after that observation.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.WarMachine.Proof2.PrecisionAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.TokenObservation
open DarkTower.WarMachine.LikelihoodPrecision
open DarkTower.WarMachine.DirichletLearning (Trial)
open DarkTower.WarMachine.Proof2.AdjudicationCounts
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.LikelihoodAtCounts
open DarkTower.WarMachine.Proof2.TrialAtCandidate

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex]

/-- Turn a trial list whose length is known to be `T` into B.19's
`Fin T`-indexed family. -/
def trialVector (t : Trial (Finset V) (Finset V)) {T : ℕ}
    (hlen : t.length = T) : Fin T → ((Finset V → ℝ) × (Finset V → ℝ)) :=
  fun i => t[i.val]'(by simpa [hlen] using i.isLt)

/-- The two sources of absence remain distinct. -/
inductive PrecisionAtCandidateAbsence (V PolicyIndex : Type*) where
  | kernel (cause : KernelAbsence V)
  | trial (cause : TrialAtCandidateAbsence V PolicyIndex)

/-- **RETIRED 2026-12-07 — does not describe what a click computes.** Replaced for that purpose by `DarkTower.WarMachine.MachinePrecision.machinePrecisionMap`. The row is evidence-channel precision; this declaration is a counted candidate-likelihood posterior at another grain. The successor states the live channel map; the functions are not identified by a theorem. Kept because other modules use it and it remains a true statement about its own model.

B.19 at the counted likelihood and the machine's own candidate-model
trial of length `T`. -/
def machinePrecisionAtCandidate
    (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (prior : PrecisionPrior) (ζ : ℝ) (T : ℕ) :
    Except (PrecisionAtCandidateAbsence V PolicyIndex) ℝ :=
  match hk : machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match ht : machineTrialAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs T with
    | .error a => .error (.trial a)
    | .ok t =>
      .ok (betaPosterior prior (tokenLikelihood k.rates)
        (trialVector t (machineTrialAtCandidate_length records classOf kindOf M
          patternsOf inputsAt world obs T t ht)) ζ)

/-- On the two successful source arms, the value is B.19 at the counted
likelihood and the exact machine trial; every indexed entry is the one-hot
`obs (τ+1)` paired with the successful posterior at `τ+1`. -/
theorem machinePrecisionAtCandidate_eq
    (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (prior : PrecisionPrior) (ζ : ℝ) (T : ℕ)
    (k : CountedKernel V) (t : Trial (Finset V) (Finset V))
    (hk : machineKernel records classOf kindOf = .ok k)
    (ht : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = .ok t) :
    let hlen := machineTrialAtCandidate_length records classOf kindOf M
      patternsOf inputsAt world obs T t ht
    machinePrecisionAtCandidate records classOf kindOf M patternsOf inputsAt
        world obs prior ζ T =
      .ok (betaPosterior prior (tokenLikelihood k.rates)
        (trialVector t hlen) ζ) ∧
      ∀ τ : Fin T, ∃ μ,
        machineTrajectoryAtCandidate records classOf kindOf M patternsOf
          inputsAt world obs (τ.val + 1) = .ok μ ∧
        trialVector t hlen τ = (oneHotObs (obs (τ.val + 1)), μ) := by
  dsimp only
  constructor
  · unfold machinePrecisionAtCandidate
    split
    · rename_i a ha
      rw [hk] at ha
      cases ha
    · rename_i k' hk'
      rw [hk] at hk'
      cases hk'
      split
      · rename_i a ha
        rw [ht] at ha
        cases ha
      · rename_i t' ht'
        rw [ht] at ht'
        cases ht'
        rfl
  · intro τ
    have hi : τ.val < t.length := by
      rw [machineTrialAtCandidate_length records classOf kindOf M patternsOf
        inputsAt world obs T t ht]
      exact τ.isLt
    obtain ⟨μ, hμ, hget⟩ := machineTrialAtCandidate_get records classOf kindOf M
      patternsOf inputsAt world obs T t ht τ.val hi
    exact ⟨μ, hμ, by simpa [trialVector] using hget⟩

/-- A refused trial is preserved when the counted kernel exists. -/
theorem machinePrecisionAtCandidate_refusedTrial
    (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (prior : PrecisionPrior) (ζ : ℝ) (T : ℕ)
    (k : CountedKernel V) (a : TrialAtCandidateAbsence V PolicyIndex)
    (hk : machineKernel records classOf kindOf = .ok k)
    (ht : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = .error a) :
    machinePrecisionAtCandidate records classOf kindOf M patternsOf inputsAt
      world obs prior ζ T = .error (.trial a) := by
  unfold machinePrecisionAtCandidate
  split
  · rename_i a' ha
    rw [hk] at ha
    cases ha
  · rename_i k' hk'
    rw [hk] at hk'
    cases hk'
    split
    · rename_i a' ha
      rw [ht] at ha
      cases ha
      rfl
    · rename_i t ht'
      rw [ht] at ht'
      cases ht'

/-- A refused counted kernel is preserved by name and the trial is not used. -/
theorem machinePrecisionAtCandidate_absentKernel
    (records : List (Record κ V))
    (classOf : V → κ) (kindOf : κ → ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (prior : PrecisionPrior) (ζ : ℝ) (T : ℕ)
    (a : KernelAbsence V) (h : machineKernel records classOf kindOf = .error a) :
    machinePrecisionAtCandidate records classOf kindOf M patternsOf inputsAt
      world obs prior ζ T = .error (.kernel a) := by
  unfold machinePrecisionAtCandidate
  rw [h]

section ObservationDifference

variable {S O : Type*} [Fintype S] [Fintype O]

/-- Replace only the observed outcome vector at one tick, retaining that
tick's state posterior and every other trial entry. -/
def trialWithObservation {T : ℕ} (trial : Fin T → (O → ℝ) × (S → ℝ))
    (j : Fin T) (observed : O → ℝ) : Fin T → (O → ℝ) × (S → ℝ) :=
  fun τ => if τ = j then (observed, (trial j).2) else trial τ

/-- **The observed outcome is used by B.19.** Replacing the observation at
one tick changes the posterior rate by exactly the old-minus-new observation
term, weighted by `ln A` and that tick's state posterior. -/
theorem betaPosterior_trialWithObservation_sub {T : ℕ}
    (prior : PrecisionPrior) (A : S → O → ℝ)
    (trial : Fin T → (O → ℝ) × (S → ℝ)) (ζ : ℝ)
    (j : Fin T) (observed : O → ℝ) :
    betaPosterior prior A (trialWithObservation trial j observed) ζ -
        betaPosterior prior A trial ζ =
      ∑ o, ∑ s, ((trial j).1 o - observed o) *
        Real.log (A s o) * (trial j).2 s := by
  let term (tr : Fin T → (O → ℝ) × (S → ℝ)) (τ : Fin T) : ℝ :=
    ∑ o, ∑ s, ((∑ s', precisionLikelihood ζ A s' o * (tr τ).2 s') -
      (tr τ).1 o) * Real.log (A s o) * (tr τ).2 s
  change (prior.beta + ∑ τ, term (trialWithObservation trial j observed) τ) -
      (prior.beta + ∑ τ, term trial τ) = _
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  calc
    ∑ τ, (term (trialWithObservation trial j observed) τ - term trial τ) =
        ∑ τ, if τ = j then
          (∑ o, ∑ s, ((trial j).1 o - observed o) *
            Real.log (A s o) * (trial j).2 s)
        else 0 := by
      apply Finset.sum_congr rfl
      intro τ _
      by_cases hτ : τ = j
      · subst τ
        simp [term, trialWithObservation]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro o _
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _
        ring
      · simp [term, trialWithObservation, hτ]
    _ = ∑ o, ∑ s, ((trial j).1 o - observed o) *
          Real.log (A s o) * (trial j).2 s := by simp

end ObservationDifference

#print axioms trialVector
#print axioms PrecisionAtCandidateAbsence
#print axioms machinePrecisionAtCandidate
#print axioms machinePrecisionAtCandidate_eq
#print axioms machinePrecisionAtCandidate_refusedTrial
#print axioms machinePrecisionAtCandidate_absentKernel
#print axioms trialWithObservation
#print axioms betaPosterior_trialWithObservation_sub

end
end DarkTower.WarMachine.Proof2.PrecisionAtCandidate
