import DarkTower.WarMachine.FittedSquarePattern
import DarkTower.WarMachine.CascadeCoApplyGNovelty

/-!
# G(π) for a fitted policy

DRAFT for Joe's reading (claude-27, 2026-12-05). Nothing is built on this module yet.

Joe, 2026-12-05: "the real score is G(π) so we are not scoring cascades 'in the abstract' but in
their applied (doubled/fitted) version."

Expected free energy is a function of a policy (Da Costa et al. 2020, equation 42,
`refs/dacosta2020.txt:1403-1409`; Friston et al. 2017, `refs/friston2017.txt:323-340`, a policy is
its action at each epoch). This module says what the policy is when the units of action are
design patterns: it is a family of squares *fitted to this work*
(`FittedSquarePattern.FittedSquare`), together with the belief about where the work stands and how
outcomes are observed. A cascade of library patterns that has not been fitted is not yet a policy
and has no G: the score refuses it (`G_unfitted`). A fitted family whose joins contain a cycle is
refused too (`G_cyclic`). Otherwise G is the one canonical score, `scoreCascadeCoN`, applied to
the fitted squares read as applied patterns (`G_fitted`); nothing new is computed here.

The things to be done by the work enter as units of the same family. In the worked example (futon2
`holes/labs/E-interpret-at-the-click/stop_5a2_scored.clj`) each is a unit that needs nothing and
makes its token with the chance that it gets done. That is how the example did it, not a
requirement of this module.

Not stated here: where the counts come from (the record of how often each unit's regularity stood
or was refuted on earlier work); the preference schedule `c` (the mission's wants read as preferred
outcomes; `WantFreeEnergy`).
-/

namespace DarkTower.WarMachine.FittedPolicyG

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.CascadeCoApplyG
open DarkTower.WarMachine.CascadeCoApplyGNovelty
open DarkTower.WarMachine.FittedSquarePattern
open DarkTower.WarMachine.Proof2.ContainmentOrder

noncomputable section

/-- A policy over units `ι`: the squares fitted to this work, if the fitting has been done; the
belief about the present state; how states are observed; and each unit's record. -/
structure FittedPolicy (ι V : Type*) (O : Type) [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] where
  fitted : Option (ι → FittedSquare V)
  initial : ProbabilityKernel Unit (Finset V)
  observation : ProbabilityKernel (Finset V) O
  counts : ι → ℝ × ℝ
  counts_pos : ∀ p, 0 < (counts p).1 ∧ 0 < (counts p).2

variable {ι V : Type*} {O : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]

/-- The policy as the candidate the canonical score consumes. -/
def FittedPolicy.candidate (π : FittedPolicy ι V O) : CandidateN ι V O where
  patterns := π.fitted.map (fun f i => applied (f i))
  initial := π.initial
  observation := π.observation
  counts := π.counts
  counts_pos := π.counts_pos

/-- G(π): the canonical co-application score of the fitted policy. -/
def G [Fintype O] (π : FittedPolicy ι V O) (H : ℕ) (c : Fin H → ProbabilityKernel Unit O) :
    Except CascadeCoApplyG.Refusal ℝ :=
  scoreCascadeCoN π.candidate H c

/-- A cascade that has not been fitted to the work has no G. -/
theorem G_unfitted [Fintype O] (π : FittedPolicy ι V O) (H : ℕ)
    (c : Fin H → ProbabilityKernel Unit O) (h : π.fitted = none) :
    G π H c = .error .missingInterpretation := by
  unfold G scoreCascadeCoN scoreCascadeCo
  simp [FittedPolicy.candidate, h]

/-- A fitted family whose joins contain a cycle has no G. -/
theorem G_cyclic [Fintype O] (π : FittedPolicy ι V O) (H : ℕ)
    (c : Fin H → ProbabilityKernel Unit O) (f : ι → FittedSquare V) (h : π.fitted = some f)
    (hc : ¬ acyclicDescent (feeds f)) :
    G π H c = .error .cyclicContainment := by
  have hc' : ¬ acyclicDescent (containmentOrder (fun i => applied (f i))) := hc
  unfold G scoreCascadeCoN scoreCascadeCo
  simp [FittedPolicy.candidate, h, hc']

/-- For a fitted family, G is the canonical score of its applied patterns. -/
theorem G_fitted [Fintype O] (π : FittedPolicy ι V O) (H : ℕ)
    (c : Fin H → ProbabilityKernel Unit O) (f : ι → FittedSquare V) (h : π.fitted = some f) :
    G π H c = scoreCascadeCoN
      { patterns := some (fun i => applied (f i)), initial := π.initial,
        observation := π.observation, counts := π.counts, counts_pos := π.counts_pos } H c := by
  unfold G FittedPolicy.candidate
  simp [h]

end

end DarkTower.WarMachine.FittedPolicyG
