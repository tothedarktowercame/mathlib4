import DarkTower.AIF.ClickEndingObservation
import DarkTower.WarMachine.WantFreeEnergy

/-!
# Step-indexed observations for the want-law scorer

Da Costa et al. give a single likelihood matrix A: “The likelihood matrix A
encodes the probabilities of state-outcome pairs”
(`refs/dacosta2020.txt:422`). Parr and Friston describe repeatedly sampling
from that same A at successive discrete times (`refs/parr2019gfe.txt:114-116`).
The literature search found no passage that directly specifies a likelihood
whose matrix itself changes with the planning epoch.

The family `a t` below is therefore not taken from a passage. It is written
to follow the click's ending-class emission, which differs at the last scored
step (futon2 `observation_model.clj`, `class-predictive`). A family indexed by
step can be read as one fixed likelihood on a state extended by a clock; that
equivalence is NOT proved in this file, and until it is, nothing here shows
the indexed scorer is an instance of the literature's fixed-A model. The
existing fixed-kernel scorer is unchanged.

The fixture at the end proves the last-step term for a state law supplied
directly (`alignmentQ2`); it does not derive that law from `coKernel`, and it
does not evaluate `scoreCascadeCoNIndexed'` on a candidate.
-/

namespace DarkTower.WarMachine.WantFreeEnergyIndexed

open scoped BigOperators
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CascadeCoApplyG
open DarkTower.WarMachine.CascadeCoApplyGNovelty
open DarkTower.WarMachine.WantFreeEnergy
open DarkTower.WarMachine.Proof2.ContainmentOrder
open DarkTower.AIF.ClickEndingObservation

noncomputable section

variable {X : Type*} {O : Type} [Fintype X] [Fintype O]

/-- G′ over a horizon when the likelihood read at step `t+1` is `a t`. -/
def totalGIndexed' (q : ProbabilityKernel Unit X) (b : ProbabilityKernel X X)
    (T : ℕ) (a : Fin T → ProbabilityKernel X O) (w : Fin T → WantEffect O) : ℝ :=
  ∑ t : Fin T, stepG' (prediction q b (t.val + 1)) (a t) (w t)

/-- The want-law score with a likelihood indexed by the scored step. -/
def scoreWithKernelIndexed' {V : Type*} [Fintype V] [DecidableEq V]
    (initial : ProbabilityKernel Unit (Finset V))
    (transition : ProbabilityKernel (Finset V) (Finset V)) (H : ℕ)
    (observation : Fin H → ProbabilityKernel (Finset V) O)
    (w : Fin H → WantEffect O) : Except CascadeCoApplyG.Refusal ℝ :=
  if ∀ t, 0 < chance (push (prediction initial transition (t.val + 1)) (observation t)) (w t)
  then .ok (totalGIndexed' initial transition H observation w)
  else .error .inadmissibleRisk

/-- Indexed G′ over a co-application candidate, with G's structural refusals. -/
def scoreCascadeCoIndexed' {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (candidate : Candidate ι V O)
    (H : ℕ) (observation : Fin H → ProbabilityKernel (Finset V) O)
    (w : Fin H → WantEffect O) : Except CascadeCoApplyG.Refusal ℝ := by
  classical
  exact match candidate.patterns with
  | none => .error .missingInterpretation
  | some pat => if acyclicDescent (containmentOrder pat) then
      scoreWithKernelIndexed' candidate.initial (coKernel pat) H observation w
    else .error .cyclicContainment

/-- Indexed G′ minus the same horizon novelty aggregate as `scoreCascadeCoN'`. -/
def scoreCascadeCoNIndexed' {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (candidate : CandidateN ι V O)
    (H : ℕ) (observation : Fin H → ProbabilityKernel (Finset V) O)
    (w : Fin H → WantEffect O) : Except CascadeCoApplyG.Refusal ℝ :=
  match scoreCascadeCoIndexed' candidate.toCandidate H observation w with
  | .error e => .error e
  | .ok g => match candidate.patterns with
    | none => .error .missingInterpretation
    | some pat => .ok (g - totalNovelty pat candidate.counts candidate.initial H)

/-- A constant indexed likelihood reduces to the original horizon quantity. -/
theorem totalGIndexed_const (q : ProbabilityKernel Unit X) (b : ProbabilityKernel X X)
    (a : ProbabilityKernel X O) (T : ℕ) (w : Fin T → WantEffect O) :
    totalGIndexed' q b T (fun _ => a) w = totalG' q b a T w := by
  rfl

/-- A constant indexed likelihood reduces to the original kernel scorer. -/
theorem scoreWithKernelIndexed_const {V : Type*} [Fintype V] [DecidableEq V]
    (initial : ProbabilityKernel Unit (Finset V))
    (a : ProbabilityKernel (Finset V) O)
    (transition : ProbabilityKernel (Finset V) (Finset V)) (H : ℕ)
    (w : Fin H → WantEffect O) :
    scoreWithKernelIndexed' initial transition H (fun _ => a) w =
      scoreWithKernel' initial a transition H w := by
  rfl

/-- The structural indexed candidate scorer reduces to the original one for
a constant likelihood family. -/
theorem scoreCascadeCoIndexed_const {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (candidate : Candidate ι V O)
    (H : ℕ) (w : Fin H → WantEffect O) :
    scoreCascadeCoIndexed' candidate H (fun _ => candidate.observation) w =
      scoreCascadeCo' candidate H w := by
  classical
  unfold scoreCascadeCoIndexed' scoreCascadeCo'
  split <;> simp_all [scoreWithKernelIndexed_const]

/-- A constant indexed likelihood reduces to the original candidate scorer. -/
theorem scoreCascadeCoNIndexed_const {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] (candidate : CandidateN ι V O)
    (H : ℕ) (w : Fin H → WantEffect O) :
    scoreCascadeCoNIndexed' candidate H (fun _ => candidate.observation) w =
      scoreCascadeCoN' candidate H w := by
  classical
  unfold scoreCascadeCoNIndexed' scoreCascadeCoN'
  rw [scoreCascadeCoIndexed_const]
  cases h : scoreCascadeCo' candidate.toCandidate H w <;> simp
  cases hp : candidate.patterns <;> rfl

/-- Production uses `terminal? = (tau >= horizon)` while scoring exactly
`tau = 1,...,H`. On that range this is equality precisely at the last step,
which is the Boolean installed in this likelihood family. -/
def clickObservationFamily {Target Token : Type*} [Fintype Token]
    [DecidableEq Target] [DecidableEq Token]
    (H : ℕ) (i : Inputs Target Token) (t : Fin H) :
    ProbabilityKernel (Finset Token) CTauClassPreference.EndingClass :=
  clickEndingObservation { i with terminal := decide (t.val + 1 = H) }

def waitingObservation {Target Token : Type*} [Fintype Token]
    [DecidableEq Target] [DecidableEq Token] (i : Inputs Target Token) :
    ProbabilityKernel (Finset Token) CTauClassPreference.EndingClass :=
  clickEndingObservation { i with terminal := false }

theorem clickObservationFamily_before_last
    {Target Token : Type*} [Fintype Token]
    [DecidableEq Target] [DecidableEq Token]
    (H : ℕ) (i : Inputs Target Token) (t : Fin H) (ht : t.val + 1 ≠ H) :
    clickObservationFamily H i t = waitingObservation i := by
  simp [clickObservationFamily, waitingObservation, ht]

/-- Every preterminal member of the click family contributes exactly zero:
its prediction is the point mass at `notYetEvaluated`, its want chance is one,
and its deterministic ambiguity is zero. -/
theorem clickObservationFamily_step_before_last
    {Target Token : Type*} [Fintype Token]
    [DecidableEq Target] [DecidableEq Token]
    (H : ℕ) (i : Inputs Target Token) (t : Fin H)
    (q : ProbabilityKernel Unit (Finset Token)) (ht : t.val + 1 ≠ H) :
    stepG' q (clickObservationFamily H i t) (clickWantSchedule H t) = 0 := by
  classical
  rw [clickObservationFamily_before_last H i t ht]
  simp [clickWantSchedule, ht, stepG', wantTerm, chance, CascadeEFE.push,
    waitingObservation, clickEndingObservation, endingClass, finiteKernel,
    CascadeEFE.ambiguity, CascadeEFE.entropy,
    clickWaitingWant, kernel_sum]

/-- For every nonempty horizon, the click family makes all preterminal terms
zero, so the indexed horizon sum is exactly its last step. -/
theorem totalGIndexed_click_eq_last
    {Target Token : Type*} [Fintype Token]
    [DecidableEq Target] [DecidableEq Token]
    (H : ℕ) (i : Inputs Target Token)
    (q : ProbabilityKernel Unit (Finset Token))
    (b : ProbabilityKernel (Finset Token) (Finset Token)) :
    totalGIndexed' q b (H + 1) (clickObservationFamily (H + 1) i)
        (clickWantSchedule (H + 1)) =
      stepG' (prediction q b (H + 1))
        (clickObservationFamily (H + 1) i ⟨H, Nat.lt_succ_self H⟩)
        (clickWantSchedule (H + 1) ⟨H, Nat.lt_succ_self H⟩) := by
  classical
  unfold totalGIndexed'
  rw [Finset.sum_eq_single ⟨H, Nat.lt_succ_self H⟩]
  · intro t _ hne
    apply clickObservationFamily_step_before_last
    intro heq
    apply hne
    apply Fin.ext
    exact Nat.add_right_cancel heq
  · simp

/-! ## The production alignment fixture's exact terminal row -/

inductive AlignmentToken where | x | y
  deriving DecidableEq, Fintype

open AlignmentToken

def alignmentInputs : Inputs Unit AlignmentToken where
  target := ()
  tokenTarget := fun _ => ()
  acceptance := {y}
  targetClass := some .focused
  benefitBelowToken := none
  terminal := true

/-- The script's exact two-step state law:
`{∅ ↦ 1/4, {x} ↦ 1/2, {x,y} ↦ 1/4}`. -/
def alignmentQ2 : ProbabilityKernel Unit (Finset AlignmentToken) :=
  finiteKernel (fun _ s =>
    if s = ∅ then 1 / 4 else if s = {x} then 1 / 2 else if s = {x, y} then 1 / 4 else 0)
    (by intro u s; split_ifs <;> norm_num)
    (by
      intro u
      rw [show (Finset.univ : Finset (Finset AlignmentToken)) =
        {∅, {x}, {y}, {x, y}} by decide]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      have h₁ : ({y} : Finset AlignmentToken) ≠ {x, y} := by decide
      have h₂ : ({x, y} : Finset AlignmentToken) ≠ {x} := by decide
      simp [h₁, h₂]
      norm_num)

/-- The last-step chance in `wm_alignment_cascade_scoring.clj` is exactly
`1/4·11/20 + 3/4·1/20 = 7/40`. -/
theorem alignment_terminal_mass (s : Finset AlignmentToken)
    (c : CTauClassPreference.EndingClass) :
    (clickObservationFamily 2 alignmentInputs ⟨1, by decide⟩).mass s c =
      if (if y ∈ s then CTauClassPreference.EndingClass.focused else .stopTheLine) = c
      then 1 else 0 := by
  simp [clickObservationFamily, alignmentInputs, clickEndingObservation,
    endingClass, hasOwnAcceptance, finiteKernel]

theorem alignment_predicted_class_mass (c : CTauClassPreference.EndingClass) :
    (push alignmentQ2 (clickObservationFamily 2 alignmentInputs ⟨1, by decide⟩)).mass () c =
      if c = .focused then 1 / 4 else if c = .stopTheLine then 3 / 4 else 0 := by
  classical
  unfold push alignmentQ2
  simp only [finiteKernel]
  simp_rw [alignment_terminal_mass]
  rw [show (Finset.univ : Finset (Finset AlignmentToken)) =
    {∅, {x}, {y}, {x, y}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h₁ : ({y} : Finset AlignmentToken) ≠ {x, y} := by decide
  have h₂ : ({x, y} : Finset AlignmentToken) ≠ {x} := by decide
  cases c <;> simp [h₁, h₂] <;> norm_num

theorem alignment_last_chance :
    chance (push alignmentQ2 (clickObservationFamily 2 alignmentInputs ⟨1, by decide⟩))
      (clickWantSchedule 2 ⟨1, by decide⟩) = 7 / 40 := by
  classical
  unfold chance clickWantSchedule clickTerminalWant
  simp_rw [alignment_predicted_class_mass]
  rw [show (Finset.univ : Finset CTauClassPreference.EndingClass) =
    {.focused, .related, .unrelated, .stopTheLine, .notYetEvaluated} by decide]
  simp [finiteKernel]
  norm_num

theorem alignment_last_ambiguity :
    CascadeEFE.ambiguity alignmentQ2
      (clickObservationFamily 2 alignmentInputs ⟨1, by decide⟩) = 0 := by
  classical
  unfold CascadeEFE.ambiguity CascadeEFE.entropy alignmentQ2
  simp_rw [alignment_terminal_mass]
  rw [show (Finset.univ : Finset (Finset AlignmentToken)) =
    {∅, {x}, {y}, {x, y}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [finiteKernel]

theorem alignment_last_stepG :
    stepG' alignmentQ2 (clickObservationFamily 2 alignmentInputs ⟨1, by decide⟩)
      (clickWantSchedule 2 ⟨1, by decide⟩) = Real.log (40 / 7) := by
  unfold stepG' wantTerm
  rw [alignment_last_chance, alignment_last_ambiguity, add_zero]
  rw [show (7 / 40 : ℝ) = (40 / 7)⁻¹ by norm_num, Real.log_inv]
  ring

/-- The exact novelty arithmetic for the same counts `(1,1)` and `(2,1)`. -/
theorem alignment_total_novelty :
    (1 / 4 : ℝ) + (1 / 2 * (1 / 4) + 1 / 2 * (1 / 6)) = 11 / 24 := by
  norm_num

/-- With zero deterministic ambiguity, the fixture's whole indexed want-law
score is the terminal surprise minus its exact two-step novelty. -/
theorem alignment_whole_score_arithmetic :
    stepG' alignmentQ2 (clickObservationFamily 2 alignmentInputs ⟨1, by decide⟩)
        (clickWantSchedule 2 ⟨1, by decide⟩) - 11 / 24 =
      Real.log (40 / 7) - 11 / 24 := by
  rw [alignment_last_stepG]

#print axioms totalGIndexed_const
#print axioms scoreWithKernelIndexed_const
#print axioms scoreCascadeCoIndexed_const
#print axioms scoreCascadeCoNIndexed_const
#print axioms clickObservationFamily_before_last
#print axioms clickObservationFamily_step_before_last
#print axioms totalGIndexed_click_eq_last
#print axioms alignment_last_chance
#print axioms alignment_last_ambiguity
#print axioms alignment_last_stepG
#print axioms alignment_total_novelty
#print axioms alignment_whole_score_arithmetic

end
end DarkTower.WarMachine.WantFreeEnergyIndexed
