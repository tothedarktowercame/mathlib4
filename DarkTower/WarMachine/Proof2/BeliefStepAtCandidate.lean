import DarkTower.WarMachine.Proof2.MachineModelAtCandidate
import DarkTower.WarMachine.Proof2.BeliefStepAtMachine
import DarkTower.WarMachine.Proof2.ObservationLawAtCandidate

/-! # One belief step at the counted, candidate-indexed model -/

namespace DarkTower.WarMachine.Proof2.BeliefStepAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.ExactBeliefTrajectory
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.TransitionAtCandidate
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.ObservationLawAtCandidate

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [LinearOrder U]

/-- One belief update at counted `A` and candidate-indexed `B`. -/
def machineStepAtCandidate (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ : Finset V → ℝ) :
    Except (StepAtCountsAbsence V PolicyIndex) (Finset V → ℝ) :=
  match machineKernel records classOf kindOf with
  | .error a => .error (.kernel a)
  | .ok k =>
    match machineStep (machineModel M k patternsOf) inputsAt world obs t μ with
    | .error a => .error (.step a)
    | .ok μ' => .ok μ'

theorem machineStepAtCandidate_eq (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ μ' : Finset V → ℝ)
    (h : machineStepAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t μ = .ok μ') :
    ∃ k, machineKernel records classOf kindOf = .ok k ∧
      machineStep (machineModel M k patternsOf) inputsAt world obs t μ = .ok μ' := by
  unfold machineStepAtCandidate at h
  cases hk : machineKernel records classOf kindOf with
  | error a => simp only [hk] at h; cases h
  | ok k =>
    simp only [hk] at h
    cases hs : machineStep (machineModel M k patternsOf) inputsAt world obs t μ with
    | error a => simp only [hs] at h; cases h
    | ok x => exact ⟨k, rfl, by simpa [hs] using h⟩

/-- A successful candidate-model step used the candidate model's observation law,
and the realised observation had positive probability under that law. -/
theorem machineStepAtCandidate_ok (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ μ' : Finset V → ℝ)
    (h : machineStepAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t μ = .ok μ') :
    ∃ k u law, machineKernel records classOf kindOf = .ok k ∧
      machineObservationLawAtCandidate records classOf kindOf M patternsOf
        (inputsAt t μ) (world t) = .ok (u, law) ∧
      law (obs (t + 1)) ≠ 0 ∧
      exactUpdate (machineModel M k patternsOf).A ((machineModel M k patternsOf).B u)
        (obs (t + 1)) μ = some μ' := by
  obtain ⟨k, hk, hs⟩ := machineStepAtCandidate_eq records classOf kindOf M patternsOf
    inputsAt world obs t μ μ' h
  obtain ⟨u, law, hlaw, hpos, hup⟩ :=
    machineStep_ok (machineModel M k patternsOf) inputsAt world obs t μ μ' hs
  refine ⟨k, u, law, hk, ?_, hpos, hup⟩
  simp [machineObservationLawAtCandidate, hk, hlaw]

theorem machineStepAtCandidate_absentKernel
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ : Finset V → ℝ)
    (a : KernelAbsence V) (h : machineKernel records classOf kindOf = .error a) :
    machineStepAtCandidate records classOf kindOf M patternsOf inputsAt world obs t μ =
      .error (.kernel a) := by
  simp [machineStepAtCandidate, h]

/-- **Parr et al. 2022 eq. B.2's bound at the candidate step** (`refs/parr2022.txt:12499–12514`;
`Q(s|π) = arg min_Q F(π)` is the line after B.2, `refs/parr2022.txt:12515`): the belief
`μ'` returned by a successful candidate-model step has variational free energy no larger
than any distribution `q`, against the likelihood of the realised observation
`obs (t+1)` and the prior predicted by the candidate's own transition row. The premises
`μ` and `q` are distributions; positivity of the observation's predictive probability
comes from the successful step itself (an `exactUpdate` that returned). The proof
inverts the step (`machineStepAtCandidate_ok`) and applies the general bound
(`ExactBeliefTrajectory.exactUpdate_vfe_le`); `hB`/`hB1` are the co-application
kernel's own theorems and `hA` is `tokenLikelihood_nonneg`. -/
theorem machineStepAtCandidate_vfe_le (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ : Finset V → ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (μ' : Finset V → ℝ)
    (h : machineStepAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t μ = .ok μ')
    (q : Finset V → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) :
    ∃ k u, machineKernel records classOf kindOf = .ok k ∧
      PolicyVariationalFreeEnergy.variationalFreeEnergy
        (fun x => TokenObservation.tokenLikelihood k.rates x (obs (t + 1)))
        (predictedState
          (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) μ) μ'
        ≤ PolicyVariationalFreeEnergy.variationalFreeEnergy
          (fun x => TokenObservation.tokenLikelihood k.rates x (obs (t + 1)))
          (predictedState
            (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) μ) q := by
  obtain ⟨k, u, _law, hk, _hlaw, _hpos, hup⟩ :=
    machineStepAtCandidate_ok records classOf kindOf M patternsOf
      inputsAt world obs t μ μ' h
  have hup' : exactUpdate (TokenObservation.tokenLikelihood k.rates)
      (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) (obs (t + 1)) μ
      = some μ' := hup
  have hA : ∀ x, 0 ≤ TokenObservation.tokenLikelihood k.rates x (obs (t + 1)) :=
    fun x => TokenObservation.tokenLikelihood_nonneg k.rates x _
  have hB : ∀ s x, 0 ≤ CoApplicationAtMachine.machineCoApplyKernel (patternsOf u) s x :=
    CoApplicationAtMachine.machineCoApplyKernel_nonneg (patternsOf u)
  have hB1 : ∀ s, ∑ x, CoApplicationAtMachine.machineCoApplyKernel (patternsOf u) s x = 1 :=
    CoApplicationAtMachine.machineCoApplyKernel_rowsum (patternsOf u)
  have hnn : 0 ≤ observationProbability (TokenObservation.tokenLikelihood k.rates)
      (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) (obs (t + 1)) μ :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hA x)
      (predictedState_nonneg _ _ hB hμ0 x)
  have hne : observationProbability (TokenObservation.tokenLikelihood k.rates)
      (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) (obs (t + 1)) μ ≠ 0 := by
    intro hz
    have hn : exactUpdate (TokenObservation.tokenLikelihood k.rates)
        (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) (obs (t + 1)) μ
        = none :=
      (exactUpdate_eq_none_iff _ _ _ _).mpr hz
    rw [hn] at hup'
    cases hup'
  have hZ := lt_of_le_of_ne' hnn hne
  exact ⟨k, u, hk,
    exactUpdate_vfe_le _ _ _ _ hA hB hB1 hμ0 hμ1 hZ hup' q hq0 hq1⟩

/-- **Parr et al. 2022 eq. B.2's equality case at the candidate step**
(`refs/parr2022.txt:12499–12515`): under the same hypotheses, the variational free
energy of a distribution `q` equals `−ln P(o_{t+1})` — its smallest possible value —
iff `q` is the belief `μ'` the step returned. This is the general equality case
(`ExactBeliefTrajectory.exactUpdate_minimises_vfe`) at the candidate model's counted
likelihood and the candidate's transition row, with `q = μ'` recovered from
`Option.some` injectivity against the step's own update. -/
theorem machineStepAtCandidate_minimises_vfe
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (t : ℕ) (μ : Finset V → ℝ)
    (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (μ' : Finset V → ℝ)
    (h : machineStepAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs t μ = .ok μ')
    (q : Finset V → ℝ) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) :
    ∃ k u, machineKernel records classOf kindOf = .ok k ∧
      (PolicyVariationalFreeEnergy.variationalFreeEnergy
        (fun x => TokenObservation.tokenLikelihood k.rates x (obs (t + 1)))
        (predictedState
          (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) μ) q
        = ↑(-Real.log (observationProbability
            (TokenObservation.tokenLikelihood k.rates)
            (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u))
            (obs (t + 1)) μ))
        ↔ q = μ') := by
  obtain ⟨k, u, _law, hk, _hlaw, _hpos, hup⟩ :=
    machineStepAtCandidate_ok records classOf kindOf M patternsOf
      inputsAt world obs t μ μ' h
  have hup' : exactUpdate (TokenObservation.tokenLikelihood k.rates)
      (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) (obs (t + 1)) μ
      = some μ' := hup
  have hA : ∀ x, 0 ≤ TokenObservation.tokenLikelihood k.rates x (obs (t + 1)) :=
    fun x => TokenObservation.tokenLikelihood_nonneg k.rates x _
  have hB : ∀ s x, 0 ≤ CoApplicationAtMachine.machineCoApplyKernel (patternsOf u) s x :=
    CoApplicationAtMachine.machineCoApplyKernel_nonneg (patternsOf u)
  have hB1 : ∀ s, ∑ x, CoApplicationAtMachine.machineCoApplyKernel (patternsOf u) s x = 1 :=
    CoApplicationAtMachine.machineCoApplyKernel_rowsum (patternsOf u)
  have hnn : 0 ≤ observationProbability (TokenObservation.tokenLikelihood k.rates)
      (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) (obs (t + 1)) μ :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hA x)
      (predictedState_nonneg _ _ hB hμ0 x)
  have hne : observationProbability (TokenObservation.tokenLikelihood k.rates)
      (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) (obs (t + 1)) μ ≠ 0 := by
    intro hz
    have hn : exactUpdate (TokenObservation.tokenLikelihood k.rates)
        (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) (obs (t + 1)) μ
        = none :=
      (exactUpdate_eq_none_iff _ _ _ _).mpr hz
    rw [hn] at hup'
    cases hup'
  have hZ := lt_of_le_of_ne' hnn hne
  have key := exactUpdate_minimises_vfe _ _ _ _ hA hB hB1 hμ0 hμ1 hZ q hq0 hq1
  refine ⟨k, u, hk, ?_⟩
  constructor
  · intro hF
    have hs : exactUpdate (TokenObservation.tokenLikelihood k.rates)
        (CoApplicationAtMachine.machineCoApplyKernel (patternsOf u)) (obs (t + 1)) μ
        = some q := key.mp hF
    have h1 : (some μ' : Option (Finset V → ℝ)) = some q := hup' ▸ hs
    exact (Option.some.inj h1).symm
  · intro hq
    subst hq
    exact key.mpr hup'

end


#print axioms machineStepAtCandidate
#print axioms machineStepAtCandidate_eq
#print axioms machineStepAtCandidate_ok
#print axioms machineStepAtCandidate_absentKernel
#print axioms machineStepAtCandidate_vfe_le
#print axioms machineStepAtCandidate_minimises_vfe

end DarkTower.WarMachine.Proof2.BeliefStepAtCandidate
