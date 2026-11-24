import DarkTower.WarMachine.SelectionGainModality

/-!
# A check that fails on the tie of run 2026-11-23-d72ae3ee

The Requirements check added with the class route (13 November) fails only while
G is composition-blind: two policies with the same pick and different patterns,
same G.  Novelty alone satisfies it, so it passed while risk was the same constant
for every candidate in the field.  This module states the check that the tie
violates, and shows that the class route fails it and the two-modality route
passes it on the run's case.

`Separates obs c o₁ o₂`: two predicted outcomes that the preference `c` tells
apart, once observed through `obs`, get different risk.  The scorer's outcome
space is the image of `obs`; the class route observes only the ending class
(`Prod.fst`), the two-modality route observes the pair (`id`).

The case from the run: both picks end `unrelated`; one gains `one` (its pattern
establishes `readyCountRises` and it unblocks one item), the other `none`.

This is a standalone statement for review.  It is not wired into
`Requirements.lean`, whose changes are Joe's.
-/

namespace DarkTower.WarMachine.RiskSeparationCheck

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.R20Step
open DarkTower.WarMachine.OutcomeModalities
open DarkTower.WarMachine.SelectionGainModality

noncomputable section

/-- Risk of the point prediction of `o`, observed through `obs`, against `c`. -/
def observedRisk {O P : Type} [Fintype P] [DecidableEq P] (obs : O → P)
    (c : ProbabilityKernel Unit P) (o : O) : ℝ :=
  riskSum (point (obs o)) c

/-- The check: outcomes the full preference distinguishes get different risk
once observed through `obs` and scored against the preference on its image. -/
def Separates {O P : Type} [Fintype P] [DecidableEq P] (obs : O → P)
    (c : ProbabilityKernel Unit P) (o₁ o₂ : O) : Prop :=
  observedRisk obs c o₁ ≠ observedRisk obs c o₂

/-- The run's two predicted outcomes. -/
def interimOutcome : OuterOutcome := (.unrelated, .one)
def arxanaOutcome : OuterOutcome := (.unrelated, .none)

/-- The class route fails the check on the run's case, whatever its preference:
both outcomes are observed as `unrelated`, so their risks are equal. -/
theorem class_route_fails (cE : ProbabilityKernel Unit CTauClassPreference.EndingClass) :
    ¬ Separates Prod.fst cE interimOutcome arxanaOutcome := by
  simp [Separates, observedRisk, interimOutcome, arxanaOutcome]

/-- The two-modality route passes on the same case, under any product preference
whose gain factor tells `one` from `none`. -/
theorem two_modality_route_passes
    (cE : ProbabilityKernel Unit CTauClassPreference.EndingClass)
    (cG : ProbabilityKernel Unit ReadyGain)
    (hE : 0 < cE.mass () .unrelated) (hOne : 0 < cG.mass () .one)
    (hNone : 0 < cG.mass () .none) (hdiff : cG.mass () .one ≠ cG.mass () .none) :
    Separates id (prodKernel cE cG) interimOutcome arxanaOutcome :=
  tie_separates .unrelated cE cG hE hOne hNone hdiff

/-- The check is not vacuous on the two-modality route: with a gain preference
that does not distinguish `one` from `none`, it fails there too. -/
theorem two_modality_route_fails_when_indifferent
    (cE : ProbabilityKernel Unit CTauClassPreference.EndingClass)
    (cG : ProbabilityKernel Unit ReadyGain)
    (hE : 0 < cE.mass () .unrelated) (hOne : 0 < cG.mass () .one)
    (hNone : 0 < cG.mass () .none) (hsame : cG.mass () .one = cG.mass () .none) :
    ¬ Separates id (prodKernel cE cG) interimOutcome arxanaOutcome := by
  unfold Separates observedRisk interimOutcome arxanaOutcome
  simp only [id]
  rw [point_pair_eq_prod, point_pair_eq_prod]
  have adm : ∀ g, 0 < cG.mass () g → admissible (point g) cG := by
    intro g hg o ho
    by_cases h : o = g
    · rw [h]; exact hg
    · exfalso; apply ho; simp [point, finiteKernel, h]
  have admE : admissible (point CTauClassPreference.EndingClass.unrelated) cE := by
    intro o ho
    by_cases h : o = .unrelated
    · rw [h]; exact hE
    · exfalso; apply ho; simp [point, finiteKernel, h]
  rw [risk_prod _ _ _ _ admE (adm _ hOne), risk_prod _ _ _ _ admE (adm _ hNone),
    riskSum_point ReadyGain.one cG, riskSum_point ReadyGain.none cG, hsame]
  simp

end
end DarkTower.WarMachine.RiskSeparationCheck
