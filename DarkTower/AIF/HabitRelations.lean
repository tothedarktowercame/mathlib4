import DarkTower.AIF.Terms
import DarkTower.AIF.AmbiguityRelations
import DarkTower.WarMachine.PolicyPriorKernelWitness
import DarkTower.WarMachine.R20Graph
import DarkTower.WarMachine.R15HabitPrior

/-!
# Habit E: the census entry and the other definitions

Friston et al. 2016, eq. (7), writes the policy update with
`π = 1/β and π₀ = σ(E − π · G)` (`refs/friston2016.txt:413-419`).  The text
identifies E as prior belief about policies (`refs/friston2016.txt:269-272`),
and later says that beliefs about the selected policy accumulate evidence by
counting how often policies occur (`refs/friston2016.txt:435-442`).

Da Costa et al. 2020, Table 2, defines Π as the finite set of allowable
policies (`refs/dacosta2020.txt:292-294`).  Its policy-selection discussion
says that a fuller model may include priors over policies, usually denoted E
(`refs/dacosta2020.txt:725-728`).

The census `AIF.Habit` stores arbitrary nonnegative weights.  A
`PolicyPriorKernel` is the normalized special case.  `R20Graph.HabitPrior`
stores a weight function plus producer and run provenance, but imposes no
nonnegativity or normalization; its adapter therefore requires the former as
evidence and deliberately relates only the value function.  The count-derived
`R15HabitPrior.policyHabitPrior` is normalized over its declared menu and is
copied exactly (after the rational-to-real coercion).
-/

namespace DarkTower.AIF.HabitRelations

open scoped BigOperators
open DarkTower.AIF
open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.R15TemporalHierarchy
open DarkTower.WarMachine.R15HabitPrior

noncomputable section

/-- Normalization of a census habit over a finite policy carrier. -/
def IsNormalized {P : Type*} [Fintype P] (E : Habit P) : Prop :=
  ∑ p, E.weight p = 1

/-- Normalization over the declared policy menu used by the count-derived prior. -/
def IsNormalizedOn {P : Type*} (E : Habit P) (menu : List P) : Prop :=
  (menu.map E.weight).sum = 1

/-! ## Normalized policy-prior kernel -/

def ofPolicyPriorKernel {P : Type*} (E : PolicyPriorKernel P) : Habit P :=
  ⟨E.mass (), E.nonnegative ()⟩

theorem ofPolicyPriorKernel_weight {P : Type*} (E : PolicyPriorKernel P) (p : P) :
    (ofPolicyPriorKernel E).weight p = E.mass () p := rfl

/-- The adapter loses neither the source's mass function nor distinctions between such functions.
The source support list is representation data and is not carried by `Habit`. -/
theorem ofPolicyPriorKernel_mass_injective {P : Type*}
    {E D : PolicyPriorKernel P} (h : ofPolicyPriorKernel E = ofPolicyPriorKernel D) :
    E.mass () = D.mass () := by
  exact congrArg Habit.weight h

theorem ofPolicyPriorKernel_normalized {P : Type*} [Fintype P]
    (E : PolicyPriorKernel P) : IsNormalized (ofPolicyPriorKernel E) := by
  change ∑ p, E.mass () p = 1
  rw [← DarkTower.AIF.supportSum_eq E () (E.mass ()) (fun p h => h)]
  exact E.normalised ()

/-- The census posterior reads exactly the kernel masses; normalization does
not alter them or introduce a second normalization before the posterior. -/
theorem policyPosterior_ofPolicyPriorKernel {P : Type*} [Fintype P]
    (E : PolicyPriorKernel P) (F : P → ℝ) (G : P → EReal) (p : P) :
    policyPosterior (ofPolicyPriorKernel E) F G p =
      OutcomeRiskKL.policyPosterior (E.mass ()) F G p := rfl

theorem reference_kernel_example :
    (ofPolicyPriorKernel PolicyPriorKernelWitness.reference).weight
        PolicyPriorKernelWitness.Policy.inspect = 1 / 2 := by
  norm_num [ofPolicyPriorKernel, PolicyPriorKernelWitness.reference]

/-! ## R20 graph port -/

def ofGraphHabitPrior {P : Type} (E : R20Graph.HabitPrior P)
    (h : ∀ p, 0 ≤ E.value p) : Habit P :=
  ⟨E.value, h⟩

theorem ofGraphHabitPrior_weight {P : Type} (E : R20Graph.HabitPrior P)
    (h : ∀ p, 0 ≤ E.value p) (p : P) :
    (ofGraphHabitPrior E h).weight p = E.value p := rfl

/-- The adapter is injective on the carried value.  Producer and run id are
provenance absent from the census carrier, so whole-record injectivity is false. -/
theorem ofGraphHabitPrior_value_injective {P : Type}
    {E D : R20Graph.HabitPrior P} {hE : ∀ p, 0 ≤ E.value p}
    {hD : ∀ p, 0 ≤ D.value p}
    (h : ofGraphHabitPrior E hE = ofGraphHabitPrior D hD) :
    E.value = D.value := by
  exact congrArg Habit.weight h

theorem ofGraphHabitPrior_normalized_iff {P : Type} [Fintype P]
    (E : R20Graph.HabitPrior P) (h : ∀ p, 0 ≤ E.value p) :
    IsNormalized (ofGraphHabitPrior E h) ↔ ∑ p, E.value p = 1 := by
  rfl

private def graphExample : R20Graph.HabitPrior Bool :=
  { value := fun p => if p then 3 / 5 else 2 / 5
    producer := .selection
    runId := 17 }

theorem graph_example_true :
    (ofGraphHabitPrior graphExample (by intro p; fin_cases p <;> norm_num [graphExample])).weight
      true = 3 / 5 := by
  norm_num [ofGraphHabitPrior, graphExample]

theorem graph_example_normalized :
    IsNormalized
      (ofGraphHabitPrior graphExample (by intro p; fin_cases p <;> norm_num [graphExample])) := by
  rw [ofGraphHabitPrior_normalized_iff]
  rw [show (Finset.univ : Finset Bool) = {false, true} by decide]
  norm_num [graphExample, Finset.sum_insert]

/-! ## Count-derived click prior -/

def ofPolicyHabitPrior {Key : Type} [DecidableEq Key]
    (state : SlowState Key) (menu : List Key)
    (nonempty : menu ≠ []) (positive : PositiveAlphas state menu) : Habit Key :=
  ⟨fun policy => (policyHabitPrior state menu policy : ℝ), by
    intro policy
    have hq : 0 ≤ policyHabitPrior state menu policy := by
      apply div_nonneg
      · unfold policyAlpha
        positivity
      · exact (totalAlpha_pos nonempty positive).le
    exact_mod_cast hq⟩

theorem ofPolicyHabitPrior_weight {Key : Type} [DecidableEq Key]
    (state : SlowState Key) (menu : List Key)
    (nonempty : menu ≠ []) (positive : PositiveAlphas state menu) (policy : Key) :
    (ofPolicyHabitPrior state menu nonempty positive).weight policy =
      (policyHabitPrior state menu policy : ℝ) := rfl

/-- No two count-derived prior functions collapse under the adapter. -/
theorem ofPolicyHabitPrior_function_injective {Key : Type} [DecidableEq Key]
    {stateA stateB : SlowState Key} {menuA menuB : List Key}
    {neA : menuA ≠ []} {neB : menuB ≠ []}
    {posA : PositiveAlphas stateA menuA} {posB : PositiveAlphas stateB menuB}
    (h : ofPolicyHabitPrior stateA menuA neA posA =
      ofPolicyHabitPrior stateB menuB neB posB) :
    (fun policy => policyHabitPrior stateA menuA policy) =
      fun policy => policyHabitPrior stateB menuB policy := by
  funext policy
  have hr := congrFun (congrArg Habit.weight h) policy
  change ((policyHabitPrior stateA menuA policy : ℚ) : ℝ) =
    ((policyHabitPrior stateB menuB policy : ℚ) : ℝ) at hr
  exact_mod_cast hr

theorem ofPolicyHabitPrior_normalized_on {Key : Type} [DecidableEq Key]
    {state : SlowState Key} {menu : List Key}
    (nonempty : menu ≠ []) (positive : PositiveAlphas state menu) :
    IsNormalizedOn (ofPolicyHabitPrior state menu nonempty positive) menu := by
  unfold IsNormalizedOn
  change (menu.map (fun p => ((policyHabitPrior state menu p : ℚ) : ℝ))).sum = 1
  have hq := policyHabitPrior_sum_one nonempty positive
  have hr := congrArg (fun q : ℚ => (q : ℝ)) hq
  change (menu.map ((fun q : ℚ => (q : ℝ)) ∘ policyHabitPrior state menu)).sum = 1
  simpa using hr

inductive TwoPolicy | a | b deriving DecidableEq

/-- Raw success counts `(2,1)`, stored as the module's one-plus counts `(3,2)`. -/
private def twoState : SlowState TwoPolicy :=
  [(.a, ⟨3, 1⟩), (.b, ⟨2, 1⟩)]

private def twoMenu : List TwoPolicy := [.a, .b]

private theorem twoPositive : PositiveAlphas twoState twoMenu := by
  have hab : TwoPolicy.a ≠ TwoPolicy.b := by decide
  intro policy member
  simp [twoMenu] at member
  rcases member with rfl | rfl <;>
    norm_num [policyAlpha, twoState, countsFor, hab]

theorem click_counts_two_a :
    (ofPolicyHabitPrior twoState twoMenu (by decide) twoPositive).weight .a = 3 / 5 := by
  have hab : TwoPolicy.a ≠ TwoPolicy.b := by decide
  norm_num [ofPolicyHabitPrior, policyHabitPrior, totalAlpha, policyAlpha,
    twoState, twoMenu, countsFor, hab]

theorem click_counts_two_b :
    (ofPolicyHabitPrior twoState twoMenu (by decide) twoPositive).weight .b = 2 / 5 := by
  have hab : TwoPolicy.a ≠ TwoPolicy.b := by decide
  norm_num [ofPolicyHabitPrior, policyHabitPrior, totalAlpha, policyAlpha,
    twoState, twoMenu, countsFor, hab]

inductive ThreePolicy | a | b | c deriving DecidableEq

/-- Raw success counts `(0,0,3)`, stored as one-plus counts `(1,1,4)`. -/
private def threeState : SlowState ThreePolicy :=
  [(.a, ⟨1, 1⟩), (.b, ⟨1, 1⟩), (.c, ⟨4, 1⟩)]

private def threeMenu : List ThreePolicy := [.a, .b, .c]

private theorem threePositive : PositiveAlphas threeState threeMenu := by
  have hac : ThreePolicy.a ≠ ThreePolicy.c := by decide
  have hbc : ThreePolicy.b ≠ ThreePolicy.c := by decide
  intro policy member
  simp [threeMenu] at member
  rcases member with rfl | rfl | rfl <;>
    norm_num [policyAlpha, threeState, countsFor, hac, hbc]

theorem click_counts_three_a :
    (ofPolicyHabitPrior threeState threeMenu (by decide) threePositive).weight .a = 1 / 6 := by
  have hac : ThreePolicy.a ≠ ThreePolicy.c := by decide
  have hbc : ThreePolicy.b ≠ ThreePolicy.c := by decide
  norm_num [ofPolicyHabitPrior, policyHabitPrior, totalAlpha, policyAlpha,
    threeState, threeMenu, countsFor, hac, hbc]

theorem click_counts_three_b :
    (ofPolicyHabitPrior threeState threeMenu (by decide) threePositive).weight .b = 1 / 6 := by
  have hac : ThreePolicy.a ≠ ThreePolicy.c := by decide
  have hbc : ThreePolicy.b ≠ ThreePolicy.c := by decide
  norm_num [ofPolicyHabitPrior, policyHabitPrior, totalAlpha, policyAlpha,
    threeState, threeMenu, countsFor, hac, hbc]

theorem click_counts_three_c :
    (ofPolicyHabitPrior threeState threeMenu (by decide) threePositive).weight .c = 2 / 3 := by
  have hac : ThreePolicy.a ≠ ThreePolicy.c := by decide
  have hbc : ThreePolicy.b ≠ ThreePolicy.c := by decide
  norm_num [ofPolicyHabitPrior, policyHabitPrior, totalAlpha, policyAlpha,
    threeState, threeMenu, countsFor, hac, hbc]

end
end DarkTower.AIF.HabitRelations

#print axioms DarkTower.AIF.HabitRelations.ofPolicyPriorKernel_mass_injective
#print axioms DarkTower.AIF.HabitRelations.ofPolicyPriorKernel_normalized
#print axioms DarkTower.AIF.HabitRelations.ofGraphHabitPrior_value_injective
#print axioms DarkTower.AIF.HabitRelations.ofPolicyHabitPrior_function_injective
#print axioms DarkTower.AIF.HabitRelations.ofPolicyHabitPrior_normalized_on
#print axioms DarkTower.AIF.HabitRelations.click_counts_two_a
#print axioms DarkTower.AIF.HabitRelations.click_counts_three_c
