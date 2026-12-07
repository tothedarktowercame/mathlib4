import DarkTower.AIF.Terms
import DarkTower.WarMachine.PatternTheta
import DarkTower.WarMachine.PatternThetaNovelty
import DarkTower.WarMachine.WantFreeEnergy

/-!
# AIF term census, continued: terms the cascade-era modules introduced

`DarkTower.AIF.Terms` (2026-09-18) is the census of fundamental terms: each is
defined there or identified there with the declaration that carries it. Three
terms entered the War Machine Lean after that date and were named in no census
file (inventory: futon2 `holes/labs/wm-contract/R-NUMBERS-one-edition.md`,
"The concept half", 2026-12-06). This module identifies them. It defines
nothing new: each entry is the carrying declaration under its census name, with
the equality stated.

* **Novelty** (expected information gain about a learned parameter). Da Costa
  et al. 2020, equation (42), third term (`refs/dacosta2020.txt:1403`):
  `− E_{P(o|s) Q(s|π)} [ D_KL[ Q(A|o,s) ‖ Q(A) ] ]`. Carrier:
  `PatternThetaNovelty.novelty`, the two-outcome approximation for one
  pattern's counts.
* **Learning of the transition model B by counts.** Da Costa et al. 2020,
  Appendix A.1 "Learning B and D" (`refs/dacosta2020.txt:1199`). Carrier:
  `PatternTheta.thetaOf`, the posterior mean of one pattern's binary
  transition from prior pseudo-counts and witnessed outcomes.
* **The want term of G′.** Not the risk term of equation (42): minus the log of
  the chance that the wants are met. Source and its limits are stated in the
  header of `WantFreeEnergy` (Tull, Kleiner & St Clere Smithe 2023, Cor. 38;
  Parr & Friston 2019 for where preferences are placed). It is a named variant
  of the pragmatic term, listed here so that the census says which of the two
  a statement uses.

Learning of the initial-state prior D by counts (same appendix) has no carrier;
that absence is recorded in the inventory and is not repaired here.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes

/-- Novelty of one binary learned parameter with counts `a`, `b`
(Da Costa et al. 2020, eq. 42, third term), identified with its carrier. -/
noncomputable def parameterNovelty (a b : ℝ) : ℝ := PatternThetaNovelty.novelty a b

theorem parameterNovelty_def (a b : ℝ) :
    parameterNovelty a b = PatternThetaNovelty.novelty a b := rfl

/-- The closed form on positive counts, restated at the census name. -/
theorem parameterNovelty_eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    parameterNovelty a b = 1 / (2 * (a + b)) :=
  PatternThetaNovelty.novelty_eq a b ha hb

/-- Learned transition probability of one pattern from prior pseudo-counts and
witnessed outcomes (Da Costa et al. 2020, Appendix A.1), identified with its
carrier. -/
def transitionLearning (r : PatternTheta.ThetaReading) (xs : List Bool) : ℚ :=
  PatternTheta.thetaOf r xs

theorem transitionLearning_def (r : PatternTheta.ThetaReading) (xs : List Bool) :
    transitionLearning r xs = PatternTheta.thetaOf r xs := rfl

/-- The pragmatic term of G′: minus the log of the chance the wants are met.
A named variant of the pragmatic term, distinct from the risk of eq. 42. -/
noncomputable def wantTerm {O : Type} [Fintype O] (q : ProbabilityKernel Unit O)
    (w : WantFreeEnergy.WantEffect O) : ℝ :=
  WantFreeEnergy.wantTerm q w

theorem wantTerm_def {O : Type} [Fintype O] (q : ProbabilityKernel Unit O)
    (w : WantFreeEnergy.WantEffect O) :
    wantTerm q w = WantFreeEnergy.wantTerm q w := rfl

end DarkTower.AIF
