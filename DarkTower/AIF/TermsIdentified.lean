import DarkTower.WarMachine.ExactBeliefTrajectory

/-!
# AIF term census: generic terms identified with existing carriers

It introduces no new mathematics: every census entry below is definitionally
equal to the declaration that already carries the concept.

The literature passages checked for these identifications are:

* **Exact belief update.** Parr, Pezzulo & Friston 2022, Appendix B, equation
  (B.4) (`refs/parr2022.txt:12557`):
  `Fπ = sπ 1 i (ln sπ 1 − ln A i o1 − lnD) + ...`.
  `ExactBeliefTrajectory.exactUpdate` is the exact categorical minimiser used
  by this implementation; its module records the reductions from B.2/B.4.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine

/-! ## Exact categorical belief update -/

/-- Exact categorical belief update, identified with its existing carrier. -/
noncomputable def exactBeliefUpdate {S O : Type*} [Fintype S] [DecidableEq S]
    (A : S → O → ℝ) (B : S → S → ℝ) (o : O) (sPrev : S → ℝ) :
    Option (S → ℝ) :=
  ExactBeliefTrajectory.exactUpdate A B o sPrev

theorem exactBeliefUpdate_def {S O : Type*} [Fintype S] [DecidableEq S]
    (A : S → O → ℝ) (B : S → S → ℝ) (o : O) (sPrev : S → ℝ) :
    exactBeliefUpdate A B o sPrev =
      ExactBeliefTrajectory.exactUpdate A B o sPrev := rfl

end DarkTower.AIF
