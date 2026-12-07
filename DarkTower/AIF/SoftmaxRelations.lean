import DarkTower.AIF.Selection
import DarkTower.WarMachine.PolicyPosterior
import DarkTower.WarMachine.MachineAction

/-!
# Relations among policy-posterior definitions

The literature presents the policy posterior as a normalised exponential.
Parr, Pezzulo and Friston 2022 give the base law (`refs/parr2022.txt:3816-3821`):

> To update beliefs about policies, we find the posterior
> that minimizes the free energy:
> ∇π F = 0 ⇔
> π = σ (−G − F)

Their precision section gives the tempered law (`refs/parr2022.txt:12720-12731`):

> precision (γ ) over policies:
> P(π | γ ) = Cat(π 0 )
> π 0 = σ (−γ G)

Friston et al. 2016 print the corresponding precision/habit equation
(`refs/friston2016.txt:419` in the extracted text):

>  = 1/␤ and  0 = (E −  · G).

Da Costa et al. 2020 include habit and observed-outcome evidence
(`refs/dacosta2020.txt:726-728`):

> A more complete treatment may include priors over policies – usually denoted by E – and the evidence for a policy afforded by
> observed outcomes (usually denoted by F). These additional terms supplement the expected free energy, leading to an approximate
> posterior of the form σ(− log E − F − G) [2].

The census entry `AIF.temperedPolicyPosterior` delegates to
`PolicySelection.selectionPosterior`.  This file records the exact relation to
the raw-weight API, the older list-valued `Holes.softmax`, and the historical
production score transcribed in `MachineAction`.
-/

namespace DarkTower.AIF.SoftmaxRelations

open DarkTower.AIF
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyPrecision
open DarkTower.WarMachine.PolicySelection

noncomputable section

variable {P : Type*} [Fintype P]

/-- Turn nonnegative raw weights into the census `Habit` carrier. -/
def habitOfWeights (habit : P → ℝ) (hhabit : ∀ p, 0 ≤ habit p) : Habit P :=
  ⟨habit, hhabit⟩

omit [Fintype P] in
/-- The raw weights are recovered unchanged; the adapter loses no data. -/
theorem habitOfWeights_weight (habit : P → ℝ) (hhabit : ∀ p, 0 ≤ habit p) :
    (habitOfWeights habit hhabit).weight = habit := rfl

/-- `PolicySelection.selectionPosterior` is exactly the tempered census entry
after packaging its nonnegative habit weights. -/
theorem selectionPosterior_eq_temperedPolicyPosterior
    (t : PolicyTemperature) (habit F : P → ℝ) (G : P → EReal)
    (hhabit : ∀ p, 0 ≤ habit p) (p : P) :
    selectionPosterior t habit F G p =
      temperedPolicyPosterior t (habitOfWeights habit hhabit) F G p := rfl

/-- Both names exclude a policy with zero habit weight. -/
theorem zero_habit_excluded (t : PolicyTemperature) (habit F : P → ℝ)
    (G : P → EReal) (hhabit : ∀ p, 0 ≤ habit p) (p : P)
    (hp : habit p = 0) :
    selectionPosterior t habit F G p = 0 ∧
      temperedPolicyPosterior t (habitOfWeights habit hhabit) F G p = 0 := by
  constructor <;>
    simp [selectionPosterior, selectionWeight, temperedPolicyPosterior,
      habitOfWeights, hp]

/-- Both names exclude a policy whose expected free energy is infinite. -/
theorem top_expectedFreeEnergy_excluded (t : PolicyTemperature) (habit F : P → ℝ)
    (G : P → EReal) (hhabit : ∀ p, 0 ≤ habit p) (p : P)
    (hp : G p = ⊤) :
    selectionPosterior t habit F G p = 0 ∧
      temperedPolicyPosterior t (habitOfWeights habit hhabit) F G p = 0 := by
  constructor
  · rw [selectionPosterior, selectionWeight_top t habit F G p hp, ENNReal.zero_div]
  · change selectionPosterior t habit F G p = 0
    rw [selectionPosterior, selectionWeight_top t habit F G p hp, ENNReal.zero_div]

/-- Exact two-policy fixture: equal unit habits and zero `F,G` give mass `1/2`
through both the raw and census names. -/
theorem two_policy_equal_fixture :
    selectionPosterior ⟨1, one_pos⟩ (fun _ : Bool => 1) (fun _ => 0)
        (fun _ => (0 : EReal)) false = 1 / 2 ∧
      temperedPolicyPosterior ⟨1, one_pos⟩ (Habit.uniform Bool) (fun _ => 0)
        (fun _ => (0 : EReal)) false = 1 / 2 := by
  norm_num [selectionPosterior, selectionWeight, policyPrecision,
    temperedPolicyPosterior, Habit.uniform]

/-! ## The list-valued `Holes.softmax` -/

variable [Nonempty P]

/-- On a duplicate-free exhaustive list, with positive habit weights, finite
real `G`, zero `F`, and `tau = beta`, `Holes.softmax` is the real-valued form
of the same tempered posterior. -/
theorem holes_softmax_eq_precisionWeighted
    (t : PolicyTemperature) (habit g : P → ℝ) (l : List P)
    (hhabit : ∀ p, 0 < habit p) (hnodup : l.Nodup) (hcover : ∀ p, p ∈ l) :
    Holes.softmax Real.exp Real.log habit
        (fun p => (⟨g p⟩ : Holes.ExpectedFreeEnergyValue)) t.beta l =
      l.map (fun p => precisionWeightedPosterior t habit g (fun _ => 0) hhabit p) := by
  rw [← PolicyPosterior.softmaxWithFPi_zero habit
    (fun p => (⟨g p⟩ : Holes.ExpectedFreeEnergyValue)) t.beta l hhabit t.beta_pos
    (PolicyPrecision.enum_ne_nil l hcover) hnodup]
  exact PolicyPrecision.precisionWeightedPosterior_eq_softmaxWithFPi t habit
    (fun p => (⟨g p⟩ : Holes.ExpectedFreeEnergyValue)) (fun _ => 0) g (fun _ => 0) l
    hhabit (fun _ => rfl) (fun _ => rfl) hnodup hcover

/-- Each entry on that domain is the census posterior, embedded in `ENNReal`. -/
theorem precisionWeighted_eq_tempered
    (t : PolicyTemperature) (habit g : P → ℝ) (hhabit : ∀ p, 0 < habit p) (p : P) :
    temperedPolicyPosterior t (habitOfWeights habit (fun p => (hhabit p).le))
        (fun _ => 0) (fun p => (g p : EReal)) p =
      ENNReal.ofReal (precisionWeightedPosterior t habit g (fun _ => 0) hhabit p) :=
  selectionPosterior_all_finite t habit (fun _ => 0) g hhabit p

/-- Outside the positive-habit domain the two definitions differ: Lean's
`Real.log 0 = 0` makes the older `Holes.softmax` assign half the mass to the
zero-weight policy, while the census excludes it. -/
theorem holes_softmax_zero_habit_differs :
    Holes.softmax Real.exp Real.log (fun b : Bool => if b then 1 else 0)
        (fun _ => (⟨0⟩ : Holes.ExpectedFreeEnergyValue)) 1 [false, true] = [1 / 2, 1 / 2] ∧
      temperedPolicyPosterior ⟨1, one_pos⟩
        (habitOfWeights (fun b : Bool => if b then 1 else 0) (by intro b; cases b <;> simp))
        (fun _ => 0) (fun _ => (0 : EReal)) false = 0 := by
  constructor
  · norm_num [Holes.softmax]
  · simp [temperedPolicyPosterior, selectionPosterior, selectionWeight, habitOfWeights]

/-! ## The historical production-score transcription -/

/-- The partition function used by the historical production score. -/
def machinePartition (t : PolicyTemperature) (habit G F : P → ℝ) : ℝ :=
  ∑ p, Real.exp (MachineAction.selectionScore (G p) (Real.log (habit p)) (F p) t.beta)

omit [Nonempty P] in
/-- On positive habits and finite real `G`, the historical machine score,
normalised by its actual partition function, is exactly the real posterior
whose `ENNReal` embedding is the census posterior. -/
theorem machine_posteriorWeight_eq_precisionWeighted
    (t : PolicyTemperature) (habit G F : P → ℝ) (hhabit : ∀ p, 0 < habit p) (p : P) :
    MachineAction.posteriorWeight (machinePartition t habit G F)
        (MachineAction.selectionScore (G p) (Real.log (habit p)) (F p) t.beta) =
      precisionWeightedPosterior t habit G F hhabit p := by
  simp only [MachineAction.posteriorWeight, MachineAction.selectionScore,
    machinePartition, precisionWeightedPosterior, policyPrecision]
  congr 1
  · ring_nf
  · apply Finset.sum_congr rfl
    intro q _
    congr 1
    field_simp
    ring

/-- The exact census relation for the historical machine score. -/
theorem machine_posteriorWeight_eq_tempered
    (t : PolicyTemperature) (habit G F : P → ℝ) (hhabit : ∀ p, 0 < habit p) (p : P) :
    ENNReal.ofReal (MachineAction.posteriorWeight (machinePartition t habit G F)
        (MachineAction.selectionScore (G p) (Real.log (habit p)) (F p) t.beta)) =
      temperedPolicyPosterior t
        (habitOfWeights habit (fun q => (hhabit q).le)) F (fun q => (G q : EReal)) p := by
  rw [machine_posteriorWeight_eq_precisionWeighted t habit G F hhabit p]
  exact (selectionPosterior_all_finite t habit F G hhabit p).symm

/-- The same zero-habit boundary mismatch affects the historical score: its
raw `log 0` score is finite, whereas the census assigns zero mass. -/
theorem machine_zero_habit_differs :
    MachineAction.posteriorWeight 2 (MachineAction.selectionScore 0 (Real.log 0) 0 1) = 1 / 2 ∧
      temperedPolicyPosterior ⟨1, one_pos⟩
        (habitOfWeights (fun b : Bool => if b then 1 else 0) (by intro b; cases b <;> simp))
        (fun _ => 0) (fun _ => (0 : EReal)) false = 0 := by
  constructor
  · norm_num [MachineAction.posteriorWeight, MachineAction.selectionScore]
  · simp [temperedPolicyPosterior, selectionPosterior, selectionWeight, habitOfWeights]

#print axioms selectionPosterior_eq_temperedPolicyPosterior
#print axioms zero_habit_excluded
#print axioms top_expectedFreeEnergy_excluded
#print axioms two_policy_equal_fixture
#print axioms holes_softmax_eq_precisionWeighted
#print axioms precisionWeighted_eq_tempered
#print axioms holes_softmax_zero_habit_differs
#print axioms machine_posteriorWeight_eq_precisionWeighted
#print axioms machine_posteriorWeight_eq_tempered
#print axioms machine_zero_habit_differs

end

end DarkTower.AIF.SoftmaxRelations
