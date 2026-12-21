import DarkTower.WarMachine.SelectionGainModality
import DarkTower.WarMachine.FactorizedPreferenceSemantics

/-!
# Task execution observed in two modalities, through the same cascade G

Historical module: this checkbox/want rule has not been normative for the
running machine since 2026-12-21. It remains only as the old side of the
comparison in `LifecycleCheckboxSpecialCase`; the current lifecycle rule is
`LifecycleClickModel.ModelAdapterConsistent`.

The work run compares reading policies (cascades of patterns) for one selected
mission.  It scores them with the same canonical cascade G as selection
(`GOverCascades.cascadeGrainG`, via `CascadeCoApplyGNovelty.CandidateN`); only the
slots and outcome factors differ (Joe, 2026-11-24: "the same AIF-certified logic
applied in both places ... different cascades, different slots, different
scores.  But not 2 different fundamental models of what meaningful work is").

Selection's second modality is the gain (`SelectionGainModality`).  Execution's is
the completion of the mission's wants, the primary dimension of the factorised
preference (`FactorizedPreferenceSemantics.Completion`), whose wants are read
from the mission's own text at click time (R19).  Today that preference is
collapsed into a distribution over terminal ending classes; here it is an
outcome modality in its own right:

* outcome type `EndingClass × Completion`;
* the ending is the target class once the acceptance tokens hold (as the class
  route already observes); the completion is `completed` once every want token
  is established, otherwise `notCompleted`.  `unmeasured` is not observed from
  tokens: a refused check is a typed absence upstream, never a token state.
* θ is the posterior mean of the counts used for novelty (`Coherent`).

`execution_same_G` records that both instances are scored by one function.
`wants_separate` is the execution counterpart of `tie_separates`.
-/

namespace DarkTower.WarMachine.ExecutionWantModality

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CascadeCoApplyG
open DarkTower.WarMachine.CascadeCoApplyGNovelty
open DarkTower.WarMachine.OutcomeModalities
open DarkTower.WarMachine.FactorizedPreferenceSemantics

noncomputable section

deriving instance Fintype for Completion

/-- The ending class observed once the acceptance tokens hold. -/
def observedEnding {V : Type*} [DecidableEq V] (target : CTauClassPreference.EndingClass)
    (acceptance : Finset V) (s : Finset V) : CTauClassPreference.EndingClass :=
  if acceptance ⊆ s then target else .notYetEvaluated

/-- Completion of the mission's wants, read from the token state. -/
def observedCompletion {V : Type*} [DecidableEq V] (wants : Finset V) (s : Finset V) :
    Completion :=
  if wants ⊆ s then .completed else .notCompleted

def observationKernelW {V : Type*} [Fintype V] [DecidableEq V]
    (target : CTauClassPreference.EndingClass) (acceptance wants : Finset V) :
    ProbabilityKernel (Finset V) (CTauClassPreference.EndingClass × Completion) :=
  finiteKernel
    (fun s o => if (observedEnding target acceptance s, observedCompletion wants s) = o
      then 1 else 0)
    (by intros; show (0 : ℝ) ≤ ite _ _ _; split_ifs <;> norm_num) (by intro s; simp)

/-- A reading policy for a selected mission, with θ the posterior mean of its
counts, observed in ending class and want completion. -/
def executionCandidate {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (consumes produces forbids : ι → Finset V) (counts : ι → ℝ × ℝ)
    (counts_pos : ∀ p, 0 < (counts p).1 ∧ 0 < (counts p).2)
    (initialTokens : Finset V) (target : CTauClassPreference.EndingClass)
    (acceptance wants : Finset V) :
    CandidateN ι V (CTauClassPreference.EndingClass × Completion) where
  patterns := some fun p =>
    { consumes := consumes p
      produces := produces p
      forbids := forbids p
      theta := (counts p).1 / ((counts p).1 + (counts p).2)
      theta_nonneg := div_nonneg (counts_pos p).1.le
        (add_pos (counts_pos p).1 (counts_pos p).2).le
      theta_le_one := by
        rw [div_le_one (add_pos (counts_pos p).1 (counts_pos p).2)]
        linarith [(counts_pos p).2] }
  initial := point initialTokens
  observation := observationKernelW target acceptance wants
  counts := counts
  counts_pos := counts_pos

theorem executionCandidate_coherent {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] (consumes produces forbids : ι → Finset V) (counts : ι → ℝ × ℝ)
    (counts_pos : ∀ p, 0 < (counts p).1 ∧ 0 < (counts p).2)
    (initialTokens : Finset V) (target : CTauClassPreference.EndingClass)
    (acceptance wants : Finset V) :
    CoherentThetaCandidate.Coherent
      (executionCandidate consumes produces forbids counts counts_pos initialTokens target
        acceptance wants) :=
  ⟨_, rfl, fun _ => rfl⟩

/-- Execution G: the same canonical cascade G as selection. -/
def executionG {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (consumes produces forbids : ι → Finset V) (counts : ι → ℝ × ℝ)
    (counts_pos : ∀ p, 0 < (counts p).1 ∧ 0 < (counts p).2)
    (initialTokens : Finset V) (target : CTauClassPreference.EndingClass)
    (acceptance wants : Finset V) (H : ℕ)
    (c : Fin H → ProbabilityKernel Unit (CTauClassPreference.EndingClass × Completion)) :
    Except CascadeCoApplyG.Refusal ℝ :=
  GOverCascades.cascadeGrainG
    (executionCandidate consumes produces forbids counts counts_pos initialTokens target
      acceptance wants) H c

/-- One model: selection and execution are both `cascadeGrainG` of a `CandidateN`;
they differ only in the candidate's slots and outcome type. -/
theorem execution_same_G {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (consumes produces forbids : ι → Finset V) (counts : ι → ℝ × ℝ)
    (counts_pos : ∀ p, 0 < (counts p).1 ∧ 0 < (counts p).2)
    (initialTokens : Finset V) (target : CTauClassPreference.EndingClass)
    (acceptance wants : Finset V) (H : ℕ)
    (c : Fin H → ProbabilityKernel Unit (CTauClassPreference.EndingClass × Completion)) :
    executionG consumes produces forbids counts counts_pos initialTokens target acceptance
        wants H c =
      CascadeCoApplyGNovelty.scoreCascadeCoN
        (executionCandidate consumes produces forbids counts counts_pos initialTokens target
          acceptance wants) H c := rfl

theorem selection_same_G (policy : SelectionGOverCascades.SelectionPolicy)
    (facts : R20Step.Target → SelectionGOverCascades.SelectionFacts) (focus : R20Step.Target)
    (relation : R20Step.Target → R20Step.Target → R20Step.TargetRelation)
    (field : List R20Step.Candidate) (H : ℕ)
    (c : Fin H → ProbabilityKernel Unit R20Step.OuterOutcome) :
    SelectionGainModality.selectionG2 policy facts focus relation field H c =
      CascadeCoApplyGNovelty.scoreCascadeCoN
        (SelectionGainModality.selectionCandidate2 policy facts focus relation field) H c := rfl

/-! ## Want completion separates reading policies

Two reading policies that reach the same ending, one establishing every want and
one not, have different risk under any completion preference that distinguishes
`completed` from `notCompleted`.  Under the class route they score the same. -/

theorem wants_separate (e : CTauClassPreference.EndingClass)
    (cE : ProbabilityKernel Unit CTauClassPreference.EndingClass)
    (cW : ProbabilityKernel Unit Completion)
    (hE : 0 < cE.mass () e) (hC : 0 < cW.mass () .completed)
    (hN : 0 < cW.mass () .notCompleted)
    (hdiff : cW.mass () .completed ≠ cW.mass () .notCompleted) :
    riskSum (point (e, Completion.completed)) (prodKernel cE cW) ≠
      riskSum (point (e, Completion.notCompleted)) (prodKernel cE cW) := by
  rw [SelectionGainModality.point_pair_eq_prod, SelectionGainModality.point_pair_eq_prod]
  have adm : ∀ g, 0 < cW.mass () g → admissible (point g) cW := by
    intro g hg o ho
    by_cases h : o = g
    · rw [h]; exact hg
    · exfalso; apply ho; simp [point, finiteKernel, h]
  have admE : admissible (point e) cE := by
    intro o ho
    by_cases h : o = e
    · rw [h]; exact hE
    · exfalso; apply ho; simp [point, finiteKernel, h]
  rw [risk_prod _ _ _ _ admE (adm _ hC), risk_prod _ _ _ _ admE (adm _ hN),
    SelectionGainModality.riskSum_point (e : CTauClassPreference.EndingClass) cE,
    SelectionGainModality.riskSum_point Completion.completed cW,
    SelectionGainModality.riskSum_point Completion.notCompleted cW]
  intro h
  apply hdiff
  have hlog : Real.log (cW.mass () .completed) = Real.log (cW.mass () .notCompleted) := by
    linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr hC) (Set.mem_Ioi.mpr hN) hlog

theorem completion_read_from_tokens {V : Type*} [DecidableEq V] (wants s : Finset V)
    (h : wants ⊆ s) : observedCompletion wants s = .completed := by
  simp [observedCompletion, h]

theorem incomplete_when_a_want_is_missing {V : Type*} [DecidableEq V] (wants s : Finset V)
    (v : V) (hv : v ∈ wants) (hs : v ∉ s) : observedCompletion wants s = .notCompleted := by
  have : ¬ wants ⊆ s := fun h => hs (h hv)
  simp [observedCompletion, this]

end
end DarkTower.WarMachine.ExecutionWantModality
