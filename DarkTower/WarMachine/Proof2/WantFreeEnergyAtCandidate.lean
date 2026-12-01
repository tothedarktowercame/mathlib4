import DarkTower.WarMachine.Proof2.StartingBeliefAtMachine
import DarkTower.WarMachine.Proof2.TrajectoryAtCandidate

/-!
# G′ with starting belief, transition and likelihood all supplied by the machine

`WantFreeEnergy.totalG'` takes its starting belief `q`, transition `b` and
likelihood `a` as free parameters.  The forward model of Da Costa et al. 2020,
Table 2 (`refs/dacosta2020.txt:316-322`) has all three — `D`, `B`, `A` — and
G′ itself is the want-based pragmatic term of Tull, Kleiner & St Clere Smithe
2023 (Cor. 38, Prop. 37; Parr & Friston 2019's generalised free energy), as
recorded in `WantFreeEnergy`.  This module supplies all three from the
machine:

* the starting belief is the candidate trajectory belief
  `machineTrajectoryAtCandidate` at time `t`, turned into a probability kernel
  by `machineTrajectory_isDistribution` (`beliefKernel`);
* the transition is the kernel of the candidate `u`'s co-applied patterns
  (`machineCoApplyKernel (patternsOf u)`);
* the likelihood is the kernel of the counted rates
  (`tokenLikelihood k.rates`) from the adjudication records.

Kernel refusal and trajectory refusal are refusals by name
(`StepAtCountsAbsence`); no belief is defaulted.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.WarMachine.Proof2.WantFreeEnergyAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.TokenState
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.WantFreeEnergy
open DarkTower.WarMachine.TokenObservation
open DarkTower.WarMachine.Proof2.CoApplicationAtMachine
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.BeliefAtMachine
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate
open DarkTower.WarMachine.Proof2.StartingBeliefAtMachine

noncomputable section

/- G′'s outcomes are the machine's observations, themselves token states, so
`V` is a small type here (`totalG'` quantifies over `O : Type`). -/
variable {κ ι U PolicyIndex : Type*} {V : Type} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex]

/-- A finite belief with a distribution proof as a probability kernel over
states, from a single (unit) context. -/
def beliefKernel (μ : Finset V → ℝ) (hnonneg : ∀ s, 0 ≤ μ s)
    (hsum : ∑ s, μ s = 1) : ProbabilityKernel Unit (Finset V) :=
  finiteKernel (fun _ => μ) (fun _ => hnonneg) (fun _ => hsum)

theorem beliefKernel_mass (μ : Finset V → ℝ) (hnonneg : ∀ s, 0 ≤ μ s)
    (hsum : ∑ s, μ s = 1) (s : Finset V) :
    (beliefKernel μ hnonneg hsum).mass () s = μ s := rfl

/-- The candidate's co-application transition as a probability kernel. -/
def transitionKernel (patternsOf : U → ι → InterpretedPattern V) (u : U) :
    ProbabilityKernel (Finset V) (Finset V) :=
  finiteKernel (machineCoApplyKernel (patternsOf u))
    (machineCoApplyKernel_nonneg (patternsOf u))
    (machineCoApplyKernel_rowsum (patternsOf u))

theorem transitionKernel_mass (patternsOf : U → ι → InterpretedPattern V)
    (u : U) (s s' : Finset V) :
    (transitionKernel patternsOf u).mass s s' =
      machineCoApplyKernel (patternsOf u) s s' := rfl

/-- The counted likelihood as a probability kernel from states to outcomes. -/
def likelihoodKernel (k : CountedKernel V) :
    ProbabilityKernel (Finset V) (Finset V) :=
  finiteKernel (tokenLikelihood k.rates)
    (tokenLikelihood_nonneg k.rates) (tokenLikelihood_colsum k.rates)

theorem likelihoodKernel_mass (k : CountedKernel V) (s o : Finset V) :
    (likelihoodKernel k).mass s o = tokenLikelihood k.rates s o := rfl

/-- Kernels built from equal beliefs are equal (the proofs are irrelevant). -/
theorem beliefKernel_congr {μ ν : Finset V → ℝ} (h : μ = ν)
    (p1 : ∀ s, 0 ≤ μ s) (p2 : ∑ s, μ s = 1)
    (q1 : ∀ s, 0 ≤ ν s) (q2 : ∑ s, ν s = 1) :
    beliefKernel μ p1 p2 = beliefKernel ν q1 q2 := by
  subst h
  rfl

/-- At the observed point mass, `beliefKernel` is the existing
`startingKernel`. -/
theorem beliefKernel_observedBelief (s₀ : Finset V)
    (hnonneg : ∀ s, 0 ≤ observedBelief s₀ s) (hsum : ∑ s, observedBelief s₀ s = 1) :
    beliefKernel (observedBelief s₀) hnonneg hsum = startingKernel s₀ := rfl

/-- A successful candidate trajectory belief is a distribution, so it can be
the starting belief of G′. -/
theorem machineTrajectoryAtCandidate_isDistribution
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ : Finset V → ℝ)
    (h : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t = .ok μ) :
    (∀ s, 0 ≤ μ s) ∧ ∑ s, μ s = 1 := by
  obtain ⟨k, _, htraj⟩ := machineTrajectoryAtCandidate_eq records classOf kindOf
    M patternsOf inputsAt world obs t μ h
  exact machineTrajectory_isDistribution (machineModel M k patternsOf)
    inputsAt world obs t μ htraj

/-- **G′ with all three model inputs supplied by the machine.** The starting
belief is the machine's candidate trajectory belief at `t`, the transition is
candidate `u`'s co-application kernel, and the likelihood is the counted
kernel.  A kernel refusal or a trajectory refusal is a refusal by name; no
default belief is supplied. -/
def machineTotalG'AtCandidate
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (u : U) (T : ℕ)
    (w : Fin T → WantEffect (Finset V)) :
    Except (StepAtCountsAbsence V PolicyIndex) ℝ :=
  match machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match ht : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs t with
    | .error a => .error a
    | .ok μ =>
      .ok (totalG'
        (beliefKernel μ
          (machineTrajectoryAtCandidate_isDistribution records classOf kindOf M
            patternsOf inputsAt world obs t μ ht).1
          (machineTrajectoryAtCandidate_isDistribution records classOf kindOf M
            patternsOf inputsAt world obs t μ ht).2)
        (transitionKernel patternsOf u) (likelihoodKernel k) T w)

/-- On the successful arm the value is `totalG'` at exactly the counted kernel
`k` and the trajectory belief `μ` that the machine returned. -/
theorem machineTotalG'AtCandidate_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (u : U) (T : ℕ)
    (w : Fin T → WantEffect (Finset V)) (g : ℝ)
    (h : machineTotalG'AtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t u T w = .ok g) :
    ∃ (k : CountedKernel V) (μ : Finset V → ℝ)
      (hnonneg : ∀ s, 0 ≤ μ s) (hsum : ∑ s, μ s = 1),
      machineKernel records classOf kindOf = .ok k ∧
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs t = .ok μ ∧
      g = totalG' (beliefKernel μ hnonneg hsum)
        (transitionKernel patternsOf u) (likelihoodKernel k) T w := by
  unfold machineTotalG'AtCandidate at h
  split at h
  · cases h
  · rename_i k hk
    split at h
    · cases h
    · rename_i μ ht
      injection h with hg
      exact ⟨k, μ,
        (machineTrajectoryAtCandidate_isDistribution records classOf kindOf M
          patternsOf inputsAt world obs t μ ht).1,
        (machineTrajectoryAtCandidate_isDistribution records classOf kindOf M
          patternsOf inputsAt world obs t μ ht).2,
        hk, ht, hg.symm⟩

/-- A refused counted kernel is the kernel's own absence. -/
theorem machineTotalG'AtCandidate_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (u : U) (T : ℕ)
    (w : Fin T → WantEffect (Finset V)) (a : KernelAbsence V)
    (h : machineKernel records classOf kindOf = .error a) :
    machineTotalG'AtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t u T w = .error (.kernel a) := by
  simp [machineTotalG'AtCandidate, h]

/-- A refused trajectory is a refusal by name; no default belief is used. -/
theorem machineTotalG'AtCandidate_absentTrajectory
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (u : U) (T : ℕ)
    (w : Fin T → WantEffect (Finset V)) (a : StepAtCountsAbsence V PolicyIndex)
    (h : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t = .error a) :
    machineTotalG'AtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t u T w = .error a := by
  unfold machineTotalG'AtCandidate
  split
  · rename_i a' hk
    rw [machineTrajectoryAtCandidate_absentKernel records classOf kindOf M
      patternsOf inputsAt world obs t a' hk] at h
    cases h
    rfl
  · rename_i k hk
    split
    · rename_i a' ht
      rw [ht] at h
      cases h
      rfl
    · rename_i μ ht
      rw [ht] at h
      cases h

/-- **At `t = 0` the starting belief is the model's `q₀`**: when that is the
observed point mass, the value is the existing `machineTotalG'` at the same
machine-supplied transition and likelihood. -/
theorem machineTotalG'AtCandidate_zero
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (u : U) (T : ℕ)
    (w : Fin T → WantEffect (Finset V))
    (s₀ : Finset V) (hq : M.q₀ = observedBelief s₀)
    (k : CountedKernel V)
    (hk : machineKernel records classOf kindOf = .ok k) :
    machineTotalG'AtCandidate records classOf kindOf M patternsOf
      inputsAt world obs 0 u T w =
      .ok (machineTotalG' s₀ (transitionKernel patternsOf u)
        (likelihoodKernel k) T w) := by
  have hz : machineTrajectory (machineModel M k patternsOf) inputsAt world obs 0
      = .ok M.q₀ := rfl
  have htraj : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs 0 = .ok M.q₀ := by
    simp only [machineTrajectoryAtCandidate, hk, hz]
  unfold machineTotalG'AtCandidate
  split
  · rename_i a hk'
    rw [hk'] at hk
    cases hk
  · rename_i k' hk'
    rw [hk'] at hk
    cases hk
    split
    · rename_i a ht
      rw [ht] at htraj
      cases htraj
    · rename_i μ ht
      rw [htraj] at ht
      cases ht
      congr 1
      unfold machineTotalG'
      congr 1
      have hd := machineTrajectoryAtCandidate_isDistribution records classOf
        kindOf M patternsOf inputsAt world obs 0 M.q₀ htraj
      rw [hq] at hd
      exact (beliefKernel_congr hq _ _ hd.1 hd.2).trans
        (beliefKernel_observedBelief s₀ hd.1 hd.2)

#print axioms beliefKernel
#print axioms beliefKernel_mass
#print axioms beliefKernel_congr
#print axioms beliefKernel_observedBelief
#print axioms transitionKernel
#print axioms transitionKernel_mass
#print axioms likelihoodKernel
#print axioms likelihoodKernel_mass
#print axioms machineTrajectoryAtCandidate_isDistribution
#print axioms machineTotalG'AtCandidate
#print axioms machineTotalG'AtCandidate_eq
#print axioms machineTotalG'AtCandidate_absentKernel
#print axioms machineTotalG'AtCandidate_absentTrajectory
#print axioms machineTotalG'AtCandidate_zero

end
end DarkTower.WarMachine.Proof2.WantFreeEnergyAtCandidate
