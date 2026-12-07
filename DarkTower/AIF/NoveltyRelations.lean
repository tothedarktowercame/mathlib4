import DarkTower.AIF.TermsCascade
import DarkTower.WarMachine.CascadeCoApplyGNovelty
import DarkTower.WarMachine.RepairCascadeG

/-!
# Novelty: the census entry and how the other definitions relate to it

Da Costa et al. 2020, eq. (42) (`refs/dacosta2020.txt:1403-1408`) writes

> `G(π) = E_{Q(sτ|π)} [H[P(oτ|sτ)]] + D_KL[Q(sτ|π)||P(sτ)]`
> `− E_{P(oτ|sτ)Q(sτ|π)} [D_KL[Q(A|oτ,sτ)||Q(A)]]`,

and labels the third term “Novelty”.  Appendix C.3 says exactly
(`refs/dacosta2020.txt:1490-1493`): “The novelty term of (42) is
`E_{P(oτ|sτ)Q(sτ|π)} [D_KL[Q(A|oτ,sτ)||Q(A)]]`”.  Equations (55)--(57)
derive the approximation (`refs/dacosta2020.txt:1527-1554`)

> `D_KL[Q(A|oτ,sτ)||Q(A)] ≈ 1/(2a_jk) − 1/(2a_0k)`,

and eq. (58) calls its expectation “the analytical expression of the novelty
term” (`refs/dacosta2020.txt:1556-1564`).

The census entry `AIF.parameterNovelty` is identified definitionally with
`PatternThetaNovelty.novelty`; that carrier is therefore not another
definition.  `CascadeCoApplyGNovelty.expectedNovelty` is its mass-weighted sum
over enabled patterns, and `totalNovelty` is that aggregate summed over the
horizon.  `RepairCascadeG.cascadeNovelty` is the same census quantity summed
over the guarded, state-threading traversal of a repair cascade.
-/

namespace DarkTower.AIF

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.CascadeCoApplyGNovelty
open DarkTower.WarMachine.Proof2.ContainmentOrder
open DarkTower.WarMachine.Proof2.CoApplicationKernel

noncomputable section

/-- The carrier named by the census is definitionally the same quantity. -/
theorem parameterNovelty_eq_patternThetaNovelty (a b : ℝ) :
    parameterNovelty a b = PatternThetaNovelty.novelty a b := rfl

/-- Expected cascade novelty is the state-mass-weighted sum of the census
novelty over the enabled frontier. -/
theorem expectedNovelty_eq_parameterNovelty
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (pat : ι → InterpretedPattern V) (counts : ι → ℝ × ℝ)
    (initial : ProbabilityKernel Unit (Finset V)) (tau : ℕ) :
    expectedNovelty pat counts initial tau =
      ∑ s, (prediction initial (CascadeCoApplyG.coKernel pat) tau).mass () s *
        ∑ p ∈ enabledFrontier pat (containmentOrder pat) s,
          parameterNovelty (counts p).1 (counts p).2 := by
  simp only [expectedNovelty, parameterNovelty_def]

/-- Total cascade novelty is the horizon sum of the census aggregate. -/
theorem totalNovelty_eq_parameterNovelty
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (pat : ι → InterpretedPattern V) (counts : ι → ℝ × ℝ)
    (initial : ProbabilityKernel Unit (Finset V)) (H : ℕ) :
    totalNovelty pat counts initial H =
      ∑ tau : Fin H, ∑ s,
        (prediction initial (CascadeCoApplyG.coKernel pat) tau.val).mass () s *
          ∑ p ∈ enabledFrontier pat (containmentOrder pat) s,
            parameterNovelty (counts p).1 (counts p).2 := by
  simp only [totalNovelty, expectedNovelty, parameterNovelty_def]

/-- The repair-cascade aggregation, written using the census entry. -/
def repairParameterNoveltyFrom
    (counts : RepairCascadeG.PatternCounts) :
    RepairCascadeG.RepairState → RepairCascadeG.RepairCascade → ℝ
  | _, [] => 0
  | s, p :: ps =>
      if RepairCascadeG.guard p s then
        parameterNovelty (counts p).1 (counts p).2 +
          repairParameterNoveltyFrom counts (RepairCascadeG.effect p s) ps
      else repairParameterNoveltyFrom counts s ps

/-- The repair implementation is exactly the state-threading aggregation of
the census novelty. -/
theorem cascadeNoveltyFrom_eq_parameterNovelty
    (counts : RepairCascadeG.PatternCounts)
    (s : RepairCascadeG.RepairState) (c : RepairCascadeG.RepairCascade) :
    RepairCascadeG.cascadeNoveltyFrom counts s c =
      repairParameterNoveltyFrom counts s c := by
  induction c generalizing s with
  | nil => rfl
  | cons p ps ih =>
      simp only [RepairCascadeG.cascadeNoveltyFrom, repairParameterNoveltyFrom]
      split <;> simp only [parameterNovelty_def, ih]

/-- `RepairCascadeG.cascadeNovelty` is the census aggregation starting from
the injury's initial repair state. -/
theorem cascadeNovelty_eq_parameterNovelty
    (counts : RepairCascadeG.PatternCounts) (i : RepairCascadeG.InjuryState)
    (c : RepairCascadeG.RepairCascade) :
    RepairCascadeG.cascadeNovelty counts i c =
      repairParameterNoveltyFrom counts (RepairCascadeG.initialRepairState i) c := by
  exact cascadeNoveltyFrom_eq_parameterNovelty counts _ c

/-- Exact positive-count witnesses, including the two-step aggregate requested
for the relation: `1/4 + (1/2·1/4 + 1/2·1/6) = 11/24`. -/
theorem parameterNovelty_concrete_instance :
    parameterNovelty 1 1 = 1 / 4 ∧
    parameterNovelty 2 1 = 1 / 6 ∧
    (1 / 4 : ℝ) + (1 / 2 * (1 / 4) + 1 / 2 * (1 / 6)) = 11 / 24 := by
  norm_num [parameterNovelty, PatternThetaNovelty.novelty]

/-- The existing one-pattern model realizes the `1/4` aggregate. -/
theorem onePattern_parameterNovelty_less :
    totalNovelty onePattern lessTried.counts (point ∅) 1 = 1 / 4 :=
  onePattern_totalNovelty_less

/-- The same model with counts `(2,1)` realizes the `1/6` aggregate. -/
theorem onePattern_parameterNovelty_more :
    totalNovelty onePattern moreTried.counts (point ∅) 1 = 1 / 6 :=
  onePattern_totalNovelty_more

#print axioms parameterNovelty_eq_patternThetaNovelty
#print axioms expectedNovelty_eq_parameterNovelty
#print axioms totalNovelty_eq_parameterNovelty
#print axioms cascadeNoveltyFrom_eq_parameterNovelty
#print axioms cascadeNovelty_eq_parameterNovelty
#print axioms parameterNovelty_concrete_instance
#print axioms onePattern_parameterNovelty_less
#print axioms onePattern_parameterNovelty_more

end
end DarkTower.AIF
