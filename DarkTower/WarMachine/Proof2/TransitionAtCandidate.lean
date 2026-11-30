import DarkTower.WarMachine.Proof2.CoApplicationAtMachine
import DarkTower.WarMachine.Proof2.KernelAtCounts

/-!
# The transition model at the candidate chosen by the machine

The transition component `B` is indexed by the action the agent chooses:

* Da Costa et al. 2020, Table 2 calls `B` the transition probability “given
  action” (`refs/dacosta2020.txt:319-322`).
* Friston et al. 2016 says that “The B(u) matrices encode action-specific
  transitions” (`refs/friston2016.txt:647`).
* Parr et al. 2022 writes
  `P(s_{τ+1} | s_τ, π) = Cat(B_{π_τ})`
  (`refs/parr2022.txt:3619-3622`).

Accordingly, the machine's action type remains an abstract candidate type
`U`, and `patternsOf u` supplies the patterns belonging to the chosen
candidate.  What those patterns do together is the stack's co-application
rule: `B u` is `machineCoApplyKernel (patternsOf u)`.  The cited literature
decides the indexing by the choice; it does not prescribe this combination
rule.

If `patternsOf` is constant, the transition ceases to depend on the choice.
That is the habit case in Friston et al. 2016, where state transitions do not
depend on policy (`refs/friston2016.txt:279-292`), rather than the machine's
controlled transition model.
-/

namespace DarkTower.WarMachine.Proof2.TransitionAtCandidate

open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.CoApplicationAtMachine
open DarkTower.WarMachine.Proof2.CoApplicationKernel
open DarkTower.WarMachine.Proof2.ContainmentOrder

variable {ι V O U : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype V] [DecidableEq V] [Fintype O] [DecidableEq O]

/-- Replace a forward model's transition component by the co-application
kernel of the candidate selected at this step. -/
noncomputable def withCandidateTransition
    (M : ForwardModel (Finset V) O U)
    (patternsOf : U → ι → InterpretedPattern V) :
    ForwardModel (Finset V) O U :=
  { M with
    B := fun u => machineCoApplyKernel (patternsOf u)
    B_nonneg := fun u s s' => machineCoApplyKernel_nonneg (patternsOf u) s s'
    B_rowsum := fun u s => machineCoApplyKernel_rowsum (patternsOf u) s }

/-- The transition at candidate `u` is exactly the co-application kernel of
that candidate's patterns. -/
theorem withCandidateTransition_B
    (M : ForwardModel (Finset V) O U)
    (patternsOf : U → ι → InterpretedPattern V) (u : U) :
    (withCandidateTransition M patternsOf).B u =
      machineCoApplyKernel (patternsOf u) := rfl

/-- The habitual special case: when every candidate supplies the same
patterns, `B` does not depend on the candidate.  This is not the controlled
candidate-indexed case. -/
theorem withCandidateTransition_B_of_constant
    (M : ForwardModel (Finset V) O U)
    (patternsOf : U → ι → InterpretedPattern V)
    (patterns : ι → InterpretedPattern V)
    (hpatterns : ∀ u, patternsOf u = patterns) (u v : U) :
    (withCandidateTransition M patternsOf).B u =
      (withCandidateTransition M patternsOf).B v := by
  simp only [withCandidateTransition_B, hpatterns]

/-- On a chain, the transition at candidate `u` is the corresponding
precedence-list kernel. -/
theorem withCandidateTransition_B_eq_cascadeKernel_of_chain
    (M : ForwardModel (Finset V) O U)
    (patternsOf : U → ι → InterpretedPattern V) (u : U)
    {precedence : List (InterpretedPattern V)}
    (h : chainCondition (patternsOf u) (containmentOrder (patternsOf u)) precedence)
    (s s' : Finset V) :
    (withCandidateTransition M patternsOf).B u s s' =
      cascadeKernel precedence s s' :=
  machineCoApplyKernel_eq_cascadeKernel_of_chain (patternsOf u) h s s'

/-! ## A fixture in which the choice changes `B` -/

section ChoiceFixture

open ConflictFixture (Tok Idx)

theorem half_nonneg : (0 : ℝ) ≤ 1 / 2 := by norm_num
theorem half_le_one : (1 / 2 : ℝ) ≤ 1 := by norm_num

/-- Two candidates with the same pattern shape and different success
probabilities. -/
noncomputable def choicePatterns : Bool → Idx → InterpretedPattern Tok
  | false => ConflictFixture.pat (1 / 2) (1 / 2)
      half_nonneg half_le_one half_nonneg half_le_one
  | true => fixturePat

/-- For either fixture candidate, nothing consumes anything, so the machine's
containment order is the fixture's empty order. -/
theorem choicePatterns_containmentOrder (u : Bool) :
    containmentOrder (choicePatterns u) = ConflictFixture.r := by
  funext a b
  apply propext
  cases u <;> cases a <;> cases b <;>
    simp [containmentOrder, choicePatterns, fixturePat, ConflictFixture.pat,
      ConflictFixture.r]

/-- The probability of jointly producing both tokens records which candidate
was selected. -/
theorem choiceKernel_both (u : Bool) :
    machineCoApplyKernel (choicePatterns u) ∅ {Tok.a, Tok.b} =
      if u then (4 / 5 : ℝ) * (4 / 5) else (1 / 2 : ℝ) * (1 / 2) := by
  unfold machineCoApplyKernel
  rw [choicePatterns_containmentOrder]
  cases u
  · exact ConflictFixture.coApply_both _ _ _ _ _ _
  · exact ConflictFixture.coApply_both _ _ _ _ _ _

/-- Choosing a different candidate can change `B`.  Thus this model is not a
single transition kernel reused for every choice. -/
theorem candidate_choice_changes_transition :
    machineCoApplyKernel (choicePatterns false) ∅ {Tok.a, Tok.b} ≠
      machineCoApplyKernel (choicePatterns true) ∅ {Tok.a, Tok.b} := by
  rw [choiceKernel_both, choiceKernel_both]
  norm_num

end ChoiceFixture

/-! Updating the counted observation kernel `A` and the candidate transition
kernel `B` are independent record updates. -/

/-- Installing the counted observation kernel and installing the
candidate-indexed transition kernel commute. -/
theorem withCandidateTransition_withKernel_commute
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (k : KernelAtCounts.CountedKernel V) :
    withCandidateTransition (KernelAtCounts.withKernel M k) patternsOf =
      KernelAtCounts.withKernel (withCandidateTransition M patternsOf) k := rfl

#print axioms withCandidateTransition
#print axioms withCandidateTransition_B
#print axioms withCandidateTransition_B_of_constant
#print axioms withCandidateTransition_B_eq_cascadeKernel_of_chain
#print axioms half_nonneg
#print axioms half_le_one
#print axioms choicePatterns
#print axioms choicePatterns_containmentOrder
#print axioms choiceKernel_both
#print axioms candidate_choice_changes_transition
#print axioms withCandidateTransition_withKernel_commute

end DarkTower.WarMachine.Proof2.TransitionAtCandidate
