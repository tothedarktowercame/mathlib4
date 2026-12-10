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
step can be read as one fixed likelihood on a state extended by a clock;
`WantFreeEnergyClocked.totalG_clocked_eq_indexed` proves that equivalence for
every nonempty horizon. The existing fixed-kernel scorer is unchanged.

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
open DarkTower.WarMachine.Proof2.CoApplicationKernel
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
`1/4·11/23 + 3/4·1/23 = 7/46`. -/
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
      (clickWantSchedule 2 ⟨1, by decide⟩) = 7 / 46 := by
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
      (clickWantSchedule 2 ⟨1, by decide⟩) = Real.log (46 / 7) := by
  unfold stepG' wantTerm
  rw [alignment_last_chance, alignment_last_ambiguity, add_zero]
  rw [show (7 / 46 : ℝ) = (46 / 7)⁻¹ by norm_num, Real.log_inv]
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
      Real.log (46 / 7) - 11 / 24 := by
  rw [alignment_last_stepG]

/-! ## The alignment fixture through `coKernel` and the indexed scorer -/

inductive AlignmentPattern where | p | q
  deriving DecidableEq, Fintype

open AlignmentPattern

def alignmentPatterns : AlignmentPattern → InterpretedPattern AlignmentToken
  | p =>
    { consumes := ∅, produces := {x}, forbids := ∅, theta := 1 / 2
      theta_nonneg := by norm_num, theta_le_one := by norm_num }
  | q =>
    { consumes := {x}, produces := {y}, forbids := ∅, theta := 1 / 2
      theta_nonneg := by norm_num, theta_le_one := by norm_num }

/-- The exact production candidate. Its inherited `observation` is the
terminal click likelihood only to fill the old fixed-kernel field;
`scoreCascadeCoNIndexed'` uses the indexed family passed separately. -/
def alignmentCandidate : CandidateN AlignmentPattern AlignmentToken
    CTauClassPreference.EndingClass where
  patterns := some alignmentPatterns
  initial := point ∅
  observation := clickEndingObservation alignmentInputs
  counts
    | p => (1, 1)
    | q => (2, 1)
  counts_pos := by intro r; cases r <;> norm_num

private theorem alignment_order_shape {a b : AlignmentPattern}
    (h : containmentOrder alignmentPatterns a b) : a = p ∧ b = q := by
  cases a <;> cases b <;> simp_all [containmentOrder, alignmentPatterns]

private theorem alignment_reach_shape {a b : AlignmentPattern}
    (h : Reach (containmentOrder alignmentPatterns) a b) : a = p ∧ b = q := by
  induction h with
  | single edge => exact alignment_order_shape edge
  | tail path edge ih =>
      obtain ⟨rfl, rfl⟩ := ih
      have he := alignment_order_shape edge
      cases he.1

private theorem alignment_frontier_empty :
    enabledFrontier alignmentPatterns (containmentOrder alignmentPatterns) ∅ = {p} := by
  ext r
  cases r
  · simp only [enabledFrontier, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    change (CascadeTransition.guard (alignmentPatterns p) ∅ ∧
      ∀ z, CascadeTransition.guard (alignmentPatterns z) ∅ →
        ¬ Reach (containmentOrder alignmentPatterns) p z) ↔ True
    constructor
    · intro _; trivial
    · intro _
      constructor
      · simp [CascadeTransition.guard, alignmentPatterns]
      · intro z hz hr
        have hs := alignment_reach_shape hr
        rw [hs.2] at hz
        simp [CascadeTransition.guard, alignmentPatterns] at hz
  · simp [enabledFrontier, CascadeTransition.guard, alignmentPatterns]

private theorem alignment_frontier_x :
    enabledFrontier alignmentPatterns (containmentOrder alignmentPatterns) {x} = {q} := by
  ext r
  cases r
  · simp [enabledFrontier, CascadeTransition.guard, alignmentPatterns]
  · simp only [enabledFrontier, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    change (CascadeTransition.guard (alignmentPatterns q) {x} ∧
      ∀ z, CascadeTransition.guard (alignmentPatterns z) {x} →
        ¬ Reach (containmentOrder alignmentPatterns) q z) ↔ True
    constructor
    · intro _; trivial
    · intro _
      constructor
      · simp [CascadeTransition.guard, alignmentPatterns]
      · intro z hz hr
        have hs := alignment_reach_shape hr
        exact AlignmentPattern.noConfusion hs.1

private theorem alignment_coKernel_empty (s : Finset AlignmentToken) :
    (coKernel alignmentPatterns).mass ∅ s =
      if s = ∅ then 1 / 2 else if s = {x} then 1 / 2 else 0 := by
  rw [show (coKernel alignmentPatterns).mass ∅ s =
    coApplyKernel alignmentPatterns (containmentOrder alignmentPatterns) ∅ s by rfl]
  rw [coApplyKernel_of_singletonFrontier alignment_frontier_empty]
  by_cases h0 : s = ∅ <;> by_cases hx : s = {x} <;>
    simp [patternKernel, alignmentPatterns, h0, hx] <;> norm_num

private theorem alignment_coKernel_x (s : Finset AlignmentToken) :
    (coKernel alignmentPatterns).mass {x} s =
      if s = {x} then 1 / 2 else if s = {x, y} then 1 / 2 else 0 := by
  rw [show (coKernel alignmentPatterns).mass {x} s =
    coApplyKernel alignmentPatterns (containmentOrder alignmentPatterns) {x} s by rfl]
  rw [coApplyKernel_of_singletonFrontier alignment_frontier_x]
  have hneq : ({x} : Finset AlignmentToken) ≠ {x, y} := by decide
  by_cases hx : s = {x}
  · subst s
    simp [patternKernel, alignmentPatterns, hneq]
    norm_num
  · by_cases hxy : s = {x, y}
    · subst s
      simp [patternKernel, alignmentPatterns, hx, hneq.symm]
    · simp [patternKernel, alignmentPatterns, hx, hxy]

private theorem alignment_prediction_one_mass (s : Finset AlignmentToken) :
    (prediction alignmentCandidate.initial (coKernel alignmentPatterns) 1).mass () s =
      if s = ∅ then 1 / 2 else if s = {x} then 1 / 2 else 0 := by
  classical
  simp [prediction, alignmentCandidate, push, point, finiteKernel,
    alignment_coKernel_empty]

/-- The two co-application steps derive, rather than assume, the state law
used by the Clojure alignment check. -/
theorem alignment_prediction_two_mass (s : Finset AlignmentToken) :
    (prediction alignmentCandidate.initial (coKernel alignmentPatterns) 2).mass () s =
      alignmentQ2.mass () s := by
  classical
  change (push (prediction alignmentCandidate.initial (coKernel alignmentPatterns) 1)
    (coKernel alignmentPatterns)).mass () s = _
  unfold push
  simp only [finiteKernel]
  simp_rw [alignment_prediction_one_mass]
  rw [show (Finset.univ : Finset (Finset AlignmentToken)) =
    {∅, {x}, {y}, {x, y}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0x : (∅ : Finset AlignmentToken) ≠ {x} := by decide
  have h0xy : (∅ : Finset AlignmentToken) ≠ {x, y} := by decide
  have hxxy : ({x} : Finset AlignmentToken) ≠ {x, y} := by decide
  by_cases h0 : s = ∅ <;> by_cases hx : s = {x} <;>
    by_cases hxy : s = {x, y} <;>
      simp [alignment_coKernel_empty, alignment_coKernel_x, alignmentQ2, finiteKernel,
        h0x, h0x.symm, h0xy, h0xy.symm, hxxy, hxxy.symm, h0, hx, hxy] <;> norm_num

private theorem alignment_acyclic :
    acyclicDescent (containmentOrder alignmentPatterns) := by
  intro r hr
  have hs := alignment_reach_shape hr
  exact AlignmentPattern.noConfusion (hs.1.symm.trans hs.2)

/-- The indexed scorer's novelty aggregate evaluates the actual candidate,
not literal arithmetic, to the production value. -/
theorem alignmentCandidate_totalNovelty :
    totalNovelty alignmentPatterns alignmentCandidate.counts alignmentCandidate.initial 2 =
      11 / 24 := by
  classical
  unfold totalNovelty
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide]
  rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
  unfold expectedNovelty
  simp only [Fin.val_zero, Fin.val_one]
  rw [show (Finset.univ : Finset (Finset AlignmentToken)) =
    {∅, {x}, {y}, {x, y}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp_rw [alignment_prediction_one_mass]
  have hneq : ({x} : Finset AlignmentToken) ≠ {x, y} := by decide
  simp [alignmentCandidate, prediction, point, finiteKernel,
    alignment_frontier_empty, alignment_frontier_x, PatternThetaNovelty.novelty, hneq.symm]
  norm_num

private theorem alignmentCandidate_last_chance :
    chance
        (push (prediction alignmentCandidate.initial (coKernel alignmentPatterns) 2)
          (clickObservationFamily 2 alignmentInputs ⟨1, by decide⟩))
        (clickWantSchedule 2 ⟨1, by decide⟩) = 7 / 46 := by
  unfold chance push
  simp only [finiteKernel]
  simp_rw [alignment_prediction_two_mass]
  exact alignment_last_chance

private theorem alignmentCandidate_first_chance :
    chance
        (push (prediction alignmentCandidate.initial (coKernel alignmentPatterns) 1)
          (clickObservationFamily 2 alignmentInputs ⟨0, by decide⟩))
        (clickWantSchedule 2 ⟨0, by decide⟩) = 1 := by
  classical
  rw [clickObservationFamily_before_last 2 alignmentInputs ⟨0, by decide⟩ (by decide)]
  simp [chance, push, clickWantSchedule, waitingObservation, clickEndingObservation,
    endingClass, finiteKernel, clickWaitingWant, kernel_sum]

private theorem alignmentCandidate_last_ambiguity :
    CascadeEFE.ambiguity
        (prediction alignmentCandidate.initial (coKernel alignmentPatterns) 2)
        (clickObservationFamily 2 alignmentInputs ⟨1, by decide⟩) = 0 := by
  unfold CascadeEFE.ambiguity
  simp_rw [alignment_prediction_two_mass]
  exact alignment_last_ambiguity

private theorem alignmentCandidate_totalGIndexed :
    totalGIndexed' alignmentCandidate.initial (coKernel alignmentPatterns) 2
        (clickObservationFamily 2 alignmentInputs) (clickWantSchedule 2) =
      Real.log (46 / 7) := by
  rw [totalGIndexed_click_eq_last 1 alignmentInputs alignmentCandidate.initial
    (coKernel alignmentPatterns)]
  unfold stepG' wantTerm
  rw [alignmentCandidate_last_chance, alignmentCandidate_last_ambiguity, add_zero]
  rw [show (7 / 46 : ℝ) = (46 / 7)⁻¹ by norm_num, Real.log_inv]
  ring

/-- The complete indexed scorer evaluates the constructed production
candidate to exactly the same want-law score as the Clojure alignment check. -/
theorem alignmentCandidate_score :
    scoreCascadeCoNIndexed' alignmentCandidate 2
        (clickObservationFamily 2 alignmentInputs) (clickWantSchedule 2) =
      .ok (Real.log (46 / 7) - 11 / 24) := by
  have hchance : ∀ t : Fin 2,
      0 < chance
        (push (prediction alignmentCandidate.initial (coKernel alignmentPatterns) (t.val + 1))
          (clickObservationFamily 2 alignmentInputs t))
        (clickWantSchedule 2 t) := by
    intro t
    fin_cases t
    · rw [alignmentCandidate_first_chance]
      norm_num
    · rw [alignmentCandidate_last_chance]
      norm_num
  have hchance' : ∀ t : Fin 2,
      0 < chance
        (push (prediction (point ∅) (coKernel alignmentPatterns) (t.val + 1))
          (clickObservationFamily 2 alignmentInputs t))
        (clickWantSchedule 2 t) := by
    simpa [alignmentCandidate] using hchance
  have htotal : totalGIndexed' (point ∅) (coKernel alignmentPatterns) 2
      (clickObservationFamily 2 alignmentInputs) (clickWantSchedule 2) =
      Real.log (46 / 7) := by
    simpa [alignmentCandidate] using alignmentCandidate_totalGIndexed
  have hnovelty : totalNovelty alignmentPatterns
      (fun r => match r with | p => (1, 1) | q => (2, 1)) (point ∅) 2 = 11 / 24 := by
    simpa [alignmentCandidate] using alignmentCandidate_totalNovelty
  unfold scoreCascadeCoNIndexed' scoreCascadeCoIndexed'
  simp only [alignmentCandidate]
  rw [if_pos alignment_acyclic]
  unfold scoreWithKernelIndexed'
  rw [if_pos hchance']
  rw [htotal, hnovelty]

#print axioms alignment_prediction_two_mass
#print axioms alignmentCandidate_totalNovelty
#print axioms alignmentCandidate_score

/-! ## Named refusal instances for the R5 same-value boundary -/

/-- The alignment candidate with its interpretation removed. -/
def missingInterpretationCandidate : CandidateN AlignmentPattern AlignmentToken
    CTauClassPreference.EndingClass :=
  { alignmentCandidate with patterns := none }

theorem missingInterpretationCandidate_refuses :
    scoreCascadeCoNIndexed' missingInterpretationCandidate 2
        (clickObservationFamily 2 alignmentInputs) (clickWantSchedule 2) =
      .error .missingInterpretation := by
  rfl

def cycleInputs : Inputs Unit (Fin 2) where
  target := ()
  tokenTarget := fun _ => ()
  acceptance := {0}
  targetClass := some .focused
  benefitBelowToken := none
  terminal := true

/-- The established two-pattern containment cycle, packaged as a scored
candidate.  Its transition is never run because structural refusal precedes
scoring. -/
def cyclicCandidate : CandidateN Bool (Fin 2) CTauClassPreference.EndingClass where
  patterns := some Proof2.ContainmentOrder.cyclePat
  initial := point ∅
  observation := clickEndingObservation cycleInputs
  counts := fun _ => (1, 1)
  counts_pos := by intro; norm_num

theorem cyclicCandidate_refuses :
    scoreCascadeCoNIndexed' cyclicCandidate 2
        (clickObservationFamily 2 cycleInputs) (clickWantSchedule 2) =
      .error .cyclicContainment := by
  unfold scoreCascadeCoNIndexed' scoreCascadeCoIndexed'
  simp only [cyclicCandidate]
  rw [if_neg Proof2.ContainmentOrder.twoPatternCycleIsNotAcyclic]

/-- A deliberately non-production schedule used to reach the scorer's
inadmissible-risk branch. -/
def zeroWantSchedule (H : ℕ) (_ : Fin H) : WantEffect CTauClassPreference.EndingClass where
  c := fun _ => 0
  nonneg := by simp
  le_one := by simp

theorem alignmentCandidate_zeroWant_refuses :
    scoreCascadeCoNIndexed' alignmentCandidate 2
        (clickObservationFamily 2 alignmentInputs) (zeroWantSchedule 2) =
      .error .inadmissibleRisk := by
  unfold scoreCascadeCoNIndexed' scoreCascadeCoIndexed'
  simp only [alignmentCandidate]
  rw [if_pos alignment_acyclic]
  unfold scoreWithKernelIndexed'
  rw [if_neg (by
    push_neg
    exact ⟨0, by simp [chance, zeroWantSchedule]⟩)]

/-- Structural absence wins before the scorer can inspect a zero-chance
schedule. -/
theorem missingInterpretation_precedes_zeroChance :
    scoreCascadeCoNIndexed' missingInterpretationCandidate 2
        (clickObservationFamily 2 alignmentInputs) (zeroWantSchedule 2) =
      .error .missingInterpretation := by
  rfl

/-! ## A second accepted candidate: one pattern at horizon one -/

def secondPatterns : Unit → InterpretedPattern AlignmentToken
  | () =>
    { consumes := ∅, produces := {y}, forbids := ∅, theta := 3 / 4
      theta_nonneg := by norm_num, theta_le_one := by norm_num }

/-- Unlike `alignmentCandidate`, this candidate has one pattern, horizon one,
transition probability `3/4`, and concentration counts `(3,1)`. -/
def secondCandidate : CandidateN Unit AlignmentToken CTauClassPreference.EndingClass where
  patterns := some secondPatterns
  initial := point ∅
  observation := clickEndingObservation alignmentInputs
  counts := fun _ => (3, 1)
  counts_pos := by intro; norm_num

private theorem second_frontier_empty :
    enabledFrontier secondPatterns (containmentOrder secondPatterns) ∅ = {()} := by
  ext p
  rcases p with ⟨⟩
  simp only [enabledFrontier, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  change (CascadeTransition.guard (secondPatterns ()) ∅ ∧
    ∀ q, CascadeTransition.guard (secondPatterns q) ∅ →
      ¬ Reach (containmentOrder secondPatterns) () q) ↔ True
  constructor
  · intro; trivial
  · intro
    constructor
    · simp [CascadeTransition.guard, secondPatterns]
    · intro q _ hr
      induction hr with
      | single h => exact h.1 (Subsingleton.elim _ _)
      | tail _ h _ => exact h.1 (Subsingleton.elim _ _)

private theorem second_acyclic :
    acyclicDescent (containmentOrder secondPatterns) := by
  intro p hp
  induction hp with
  | single h => exact h.1 rfl
  | tail _ h _ => exact h.1 rfl

private theorem second_coKernel_empty (s : Finset AlignmentToken) :
    (coKernel secondPatterns).mass ∅ s =
      if s = ∅ then 1 / 4 else if s = {y} then 3 / 4 else 0 := by
  rw [show (coKernel secondPatterns).mass ∅ s =
    coApplyKernel secondPatterns (containmentOrder secondPatterns) ∅ s by rfl]
  rw [coApplyKernel_of_singletonFrontier second_frontier_empty]
  have hne : (∅ : Finset AlignmentToken) ≠ {y} := by decide
  simp [patternKernel, secondPatterns, hne]
  split_ifs <;> simp_all <;> norm_num

/-- The one-step state law is derived from the candidate's `coKernel`. -/
theorem secondCandidate_prediction_one (s : Finset AlignmentToken) :
    (prediction secondCandidate.initial (coKernel secondPatterns) 1).mass () s =
      if s = ∅ then 1 / 4 else if s = {y} then 3 / 4 else 0 := by
  classical
  simp [prediction, secondCandidate, push, point, finiteKernel, second_coKernel_empty]

theorem secondCandidate_class_mass (c : CTauClassPreference.EndingClass) :
    (push (prediction secondCandidate.initial (coKernel secondPatterns) 1)
      (clickObservationFamily 1 alignmentInputs ⟨0, by decide⟩)).mass () c =
      if c = .focused then 3 / 4 else if c = .stopTheLine then 1 / 4 else 0 := by
  classical
  unfold push
  simp only [finiteKernel]
  simp_rw [secondCandidate_prediction_one]
  rw [show (Finset.univ : Finset (Finset AlignmentToken)) =
    {∅, {x}, {y}, {x, y}} by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  cases c <;> simp [clickObservationFamily, clickEndingObservation, finiteKernel,
    endingClass, alignmentInputs, hasOwnAcceptance] <;> norm_num

theorem secondCandidate_chance :
    chance
        (push (prediction secondCandidate.initial (coKernel secondPatterns) 1)
          (clickObservationFamily 1 alignmentInputs ⟨0, by decide⟩))
        (clickWantSchedule 1 ⟨0, by decide⟩) = 17 / 46 := by
  classical
  unfold chance clickWantSchedule clickTerminalWant
  simp_rw [secondCandidate_class_mass]
  rw [show (Finset.univ : Finset CTauClassPreference.EndingClass) =
    {.focused, .related, .unrelated, .stopTheLine, .notYetEvaluated} by decide]
  simp
  norm_num

theorem secondCandidate_ambiguity :
    CascadeEFE.ambiguity
        (prediction secondCandidate.initial (coKernel secondPatterns) 1)
        (clickObservationFamily 1 alignmentInputs ⟨0, by decide⟩) = 0 := by
  classical
  unfold CascadeEFE.ambiguity CascadeEFE.entropy
  simp [clickObservationFamily, clickEndingObservation, finiteKernel]

theorem secondCandidate_totalNovelty :
    totalNovelty secondPatterns secondCandidate.counts secondCandidate.initial 1 = 1 / 8 := by
  classical
  unfold totalNovelty expectedNovelty
  simp [secondCandidate, prediction, point, finiteKernel, second_frontier_empty,
    PatternThetaNovelty.novelty_eq]
  norm_num

/-- A second end-to-end accepted instance, with every score component derived
from the candidate's transition, likelihood, preference and counts. -/
theorem secondCandidate_score :
    scoreCascadeCoNIndexed' secondCandidate 1
        (clickObservationFamily 1 alignmentInputs) (clickWantSchedule 1) =
      .ok (Real.log (46 / 17) - 1 / 8) := by
  have hchance : ∀ t : Fin 1,
      0 < chance
        (push (prediction secondCandidate.initial (coKernel secondPatterns) (t.val + 1))
          (clickObservationFamily 1 alignmentInputs t))
        (clickWantSchedule 1 t) := by
    intro t
    fin_cases t
    rw [secondCandidate_chance]
    norm_num
  unfold scoreCascadeCoNIndexed' scoreCascadeCoIndexed'
  simp only [secondCandidate]
  rw [if_pos second_acyclic]
  unfold scoreWithKernelIndexed'
  rw [if_pos (by simpa [secondCandidate] using hchance)]
  rw [totalGIndexed_click_eq_last 0 alignmentInputs (point ∅) (coKernel secondPatterns)]
  unfold stepG' wantTerm
  rw [show chance
      (push (prediction (point ∅) (coKernel secondPatterns) 1)
        (clickObservationFamily 1 alignmentInputs ⟨0, by decide⟩))
      (clickWantSchedule 1 ⟨0, by decide⟩) = 17 / 46 by
        simpa [secondCandidate] using secondCandidate_chance]
  rw [show CascadeEFE.ambiguity (prediction (point ∅) (coKernel secondPatterns) 1)
      (clickObservationFamily 1 alignmentInputs ⟨0, by decide⟩) = 0 by
        simpa [secondCandidate] using secondCandidate_ambiguity]
  rw [show totalNovelty secondPatterns (fun _ => (3, 1)) (point ∅) 1 = 1 / 8 by
        simpa [secondCandidate] using secondCandidate_totalNovelty]
  rw [show (17 / 46 : ℝ) = (46 / 17)⁻¹ by norm_num, Real.log_inv]
  ring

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
#print axioms secondCandidate_prediction_one
#print axioms secondCandidate_chance
#print axioms secondCandidate_ambiguity
#print axioms secondCandidate_totalNovelty
#print axioms secondCandidate_score

end
end DarkTower.WarMachine.WantFreeEnergyIndexed
