import DarkTower.WarMachine.SelectionGOverCascades
import DarkTower.WarMachine.OutcomeModalities
import DarkTower.WarMachine.CoherentThetaCandidate

/-!
# Task selection observed in two modalities, through the shared cascade G

Selection uses the one canonical cascade G (`GOverCascades.cascadeGrainG`) that
the work run uses; only its slots and outcome factors differ (Joe, 2026-11-24:
"not 2 different fundamental models of what meaningful work is").

`SelectionGOverCascades` observes one modality, the pick's ending class, with
every pattern's θ fixed at 1.  Two consequences were seen in a live click
(run `2026-11-23-d72ae3ee`, held at `:outer-selection`, `:tie-at-minimum`): every
cascade's risk was `−log C(unrelated)`, and two cascades with different picks
tied.  One cascade enacts *what-others-wait-on-first*, whose `@predicts` is "the
number of ready items rises by the predicted count"; the other enacts
*serves-a-way*.  The difference between them is an outcome the class route does
not observe.

This module adds the second modality the theory calls for (Parr et al. 2022,
appendix C.5: outcomes and preferences indexed by modality; Da Costa et al. 2020,
eq. 42: risk over predicted outcomes):

* outcome type `R20Step.OuterOutcome = EndingClass × ReadyGain`, the space the
  retired pick-only model already used;
* the gain is observed from the tokens: `readyCountRises` established gives
  `readyGain` of the pick's unblocks, otherwise `none`;
* θ is the Beta(1, 1) posterior mean, 1/2, rather than 1, so the candidate is
  `CoherentThetaCandidate.Coherent` with its own novelty counts.

`tie_separates` is the case from the run: same ending class, gains `one` and
`none`; under any gain preference that distinguishes them, the risks differ.
-/

namespace DarkTower.WarMachine.SelectionGainModality

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CascadeCoApplyG
open DarkTower.WarMachine.CascadeCoApplyGNovelty
open DarkTower.WarMachine.R20Step
open DarkTower.WarMachine.SelectionGOverCascades
open DarkTower.WarMachine.OutcomeModalities
open SelectionToken

noncomputable section

/-- A task-selection pattern with θ the mean of its Beta(1, 1) counts. -/
def mkPatternMean (consumes forbids produces : Finset SelectionToken) :
    InterpretedPattern SelectionToken where
  consumes := consumes
  produces := produces
  forbids := forbids
  theta := 1 / 2
  theta_nonneg := by norm_num
  theta_le_one := by norm_num

/-- The same guards and predictions as `SelectionGOverCascades.interpret`. -/
def interpretMean (p : SelectionPattern) : InterpretedPattern SelectionToken :=
  let q := interpret p
  mkPatternMean q.consumes q.forbids q.produces

/-- The gain observed in a token state, for a pick with `unblocks` dependents. -/
def observedGain (unblocks : ℕ) (s : Finset SelectionToken) : ReadyGain :=
  if readyCountRises ∈ s then readyGain unblocks else .none

/-- Two-modality observation: ending class and gain, read from the same state. -/
def observationKernel2 (ending : CTauClassPreference.EndingClass) (unblocks : ℕ) :
    ProbabilityKernel (Finset SelectionToken) OuterOutcome :=
  finiteKernel
    (fun s o => if (observedClass ending s, observedGain unblocks s) = o then 1 else 0)
    (by intro s o; by_cases h : (observedClass ending s, observedGain unblocks s) = o <;> simp [h]) (by intro s; simp)

/-- The canonical candidate for one selection policy, observed in two modalities. -/
def selectionCandidate2 (policy : SelectionPolicy) (facts : Target → SelectionFacts)
    (focus : Target) (relation : Target → Target → R20Step.TargetRelation)
    (field : List Candidate) :
    CandidateN (Fin policy.patterns.length) SelectionToken OuterOutcome :=
  let pick := cascadePick policy.steps (fun t => (facts t).giraffe) field
  { patterns := some (fun i => interpretMean (policy.patterns.get i))
    initial := point (match pick with
      | none => ∅
      | some c => initialTokens (facts c.target))
    observation := observationKernel2 (pickEnding focus relation pick)
      (match pick with
        | none => 0
        | some c => (facts c.target).giraffe.unblocks)
    counts := fun _ => (1, 1)
    counts_pos := fun _ => ⟨by norm_num, by norm_num⟩ }

/-- θ is the posterior mean of the counts the candidate carries for novelty. -/
theorem selectionCandidate2_coherent (policy : SelectionPolicy)
    (facts : Target → SelectionFacts) (focus : Target)
    (relation : Target → Target → R20Step.TargetRelation) (field : List Candidate) :
    CoherentThetaCandidate.Coherent (selectionCandidate2 policy facts focus relation field) := by
  refine ⟨fun i => interpretMean (policy.patterns.get i), rfl, ?_⟩
  intro i
  simp [selectionCandidate2, interpretMean, mkPatternMean]
  norm_num

/-- Selection G in two modalities: the shared canonical cascade G. -/
def selectionG2 (policy : SelectionPolicy) (facts : Target → SelectionFacts)
    (focus : Target) (relation : Target → Target → R20Step.TargetRelation)
    (field : List Candidate) (H : ℕ) (c : Fin H → ProbabilityKernel Unit OuterOutcome) :
    Except CascadeCoApplyG.Refusal ℝ :=
  GOverCascades.cascadeGrainG (selectionCandidate2 policy facts focus relation field) H c

/-! ## Which pattern establishes the gain

The run's two picks: M-interim-director (ready, unblocks 1, cone 5) under
*what-others-wait-on-first*, T-arxana-direct-reads (ready, placed work, no
unblocks) under *serves-a-way*. -/

theorem whatOthersWaitOnFirst_fires_on_unblocking_pick :
    CascadeTransition.guard (interpretMean .whatOthersWaitOnFirst) {ready, unblocks, cone} := by
  unfold CascadeTransition.guard interpretMean mkPatternMean SelectionGOverCascades.interpret mkPattern
  decide

theorem whatOthersWaitOnFirst_idle_without_unblocks :
    ¬ CascadeTransition.guard (interpretMean .whatOthersWaitOnFirst) {ready, placedWork} := by
  unfold CascadeTransition.guard interpretMean mkPatternMean SelectionGOverCascades.interpret mkPattern
  decide

theorem gain_observed_once_ready_count_rises :
    observedGain 1 {ready, unblocks, readyCountRises} = .one := by
  simp [observedGain, readyGain]

theorem no_gain_without_ready_count_rises :
    observedGain 0 {ready, placedWork, reasonNamesWay} = .none := by
  simp [observedGain]

/-! ## The tie separates

At the outcome level the two picks end in the same class and differ in gain.  The
class route scores both `−log C(e)`; with the gain modality, risk is
`−log C(e) − log C_gain(g)` (`risk_prod` on point predictions), so the two
differ exactly when the gain preference distinguishes `one` from `none`. -/

theorem riskSum_point {O : Type*} [Fintype O] [DecidableEq O]
    (o : O) (c : ProbabilityKernel Unit O) :
    riskSum (point o) c = - Real.log (c.mass () o) := by
  unfold riskSum point
  simp only [finiteKernel]
  rw [Finset.sum_eq_single o]
  · simp [klTerm, Real.log_inv]
  · intro b _ hb; simp [klTerm, hb]
  · simp

theorem point_pair_eq_prod {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (a : A) (b : B) :
    (point (a, b) : ProbabilityKernel Unit (A × B)) = prodKernel (point a) (point b) := by
  unfold point prodKernel finiteKernel
  congr 1
  funext _ ab
  obtain ⟨x, y⟩ := ab
  by_cases hx : x = a <;> by_cases hy : y = b <;> simp [hx, hy]

theorem tie_separates (e : CTauClassPreference.EndingClass)
    (cE : ProbabilityKernel Unit CTauClassPreference.EndingClass)
    (cG : ProbabilityKernel Unit ReadyGain)
    (hE : 0 < cE.mass () e) (hOne : 0 < cG.mass () .one) (hNone : 0 < cG.mass () .none)
    (hdiff : cG.mass () .one ≠ cG.mass () .none) :
    riskSum (point (e, ReadyGain.one)) (prodKernel cE cG) ≠
      riskSum (point (e, ReadyGain.none)) (prodKernel cE cG) := by
  rw [point_pair_eq_prod, point_pair_eq_prod]
  have adm : ∀ g, 0 < cG.mass () g → admissible (point g) cG := by
    intro g hg o ho
    by_cases h : o = g
    · rw [h]; exact hg
    · exfalso; apply ho; simp [point, finiteKernel, h]
  have admE : admissible (point e) cE := by
    intro o ho
    by_cases h : o = e
    · rw [h]; exact hE
    · exfalso; apply ho; simp [point, finiteKernel, h]
  rw [risk_prod _ _ _ _ admE (adm _ hOne), risk_prod _ _ _ _ admE (adm _ hNone),
    riskSum_point (e : CTauClassPreference.EndingClass) cE,
    riskSum_point ReadyGain.one cG, riskSum_point ReadyGain.none cG]
  intro h
  apply hdiff
  have := add_left_cancel h
  have hlog : Real.log (cG.mass () .one) = Real.log (cG.mass () .none) := by linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr hOne) (Set.mem_Ioi.mpr hNone) hlog

end
end DarkTower.WarMachine.SelectionGainModality
