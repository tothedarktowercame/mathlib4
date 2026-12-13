import DarkTower.AIF.Levels
import DarkTower.AIF.FactorLink

/-!
# The join between levels for several kinds of outcome and several factors

Diagram queue DQ3 (`futon2 wm-defproject.clj`), with claude-11 (whistle r20).
`Levels.Join` is the join between two levels in general; `Link.join` is the
case of one kind of upper outcome and one lower state type. This module
gives the case of `FactorLink`: several kinds of upper outcome, several lower
state factors, each factor linked to at most one kind and each kind to at
most one factor.

* `Modal.softJoint`: the likelihood of per-kind outcome vectors, in the
  paper's form (the expected log, kind by kind):
  `Π_m Π_o A_m(o|s)^{P_m(o)}`. `softJoint_point`: at point masses it is the
  likelihood of the whole observation.
* `Modal.meanJoint`: the reference's form, `Π_m Σ_o P_m(o)·A_m(o|s)`
  (`spm_MDP_VB_X.m:770`), for comparison only, as `SoftPerception` has for
  one kind. `meanJoint_point`: the same at point masses.
* `FactorLink.join`: the join. Down: the predicted whole observation gives
  each kind's predicted outcome (its marginal), and each linked factor starts
  from its link applied to that; a factor that is not linked starts from its
  marginal of the lower level's own first-state belief (`Level.prior`). Up: what is read is, for each kind and each of its
  outcomes, the vector the linked factor passes up
  (`FactorLink.ascendKind`). The kernel is each kind's likelihood, got from
  the likelihood of the whole observation as its marginal.
* `FactorLink.softLikelihood_join`: reading through this join is
  `softJoint` of the vectors passed up.

## Declared

* **An upper kind with no linked factor reads nothing from below**: its
  vector is zero, and it contributes the factor 1. In the reference such a
  kind is observed from the process; here the agent's model has no process.
* The lower first-state belief handed down is a product over factors, of
  the linked factors' descended beliefs and the other factors' marginals of
  the level's own belief; correlation between factors in that belief is not
  kept.
* The upper level's learning from the vectors passed up, per kind, is not
  assembled into an `Upper` here, so two levels with several kinds and
  factors are not yet shown to be a level (DQ14). `Level.stack` is proved
  with the one-kind upper level.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.AIF

open scoped BigOperators
open Modalities

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {Ok : M → Type u} [∀ m, Fintype (Ok m)]
  [∀ m, DecidableEq (Ok m)]

namespace Modal

variable {S : Type*} [Fintype S] [DecidableEq S] (L : Modal S Ok)

/-- **The likelihood of per-kind outcome vectors**, in the paper's form:
kind by kind, each outcome's likelihood raised to its weight. -/
noncomputable def softJoint (P : ∀ m, Ok m → ℝ) (s : S) : ℝ :=
  ∏ m, softLikelihood (L.A m) (P m) s

/-- The reference's form: kind by kind, the likelihood averaged by the
vector. For comparison only. -/
noncomputable def meanJoint (P : ∀ m, Ok m → ℝ) (s : S) : ℝ :=
  ∏ m, ∑ o, P m o * L.A m s o

/-- At point masses the per-kind reading is the likelihood of the whole
observation. -/
theorem softJoint_point (o : ∀ m, Ok m) (s : S) :
    L.softJoint (fun m a => if a = o m then 1 else 0) s = L.joint s o := by
  unfold softJoint Modal.joint prodMass
  exact Finset.prod_congr rfl fun m _ => softLikelihood_point (L.A m) (o m) s

/-- So is the reference's. -/
theorem meanJoint_point (o : ∀ m, Ok m) (s : S) :
    L.meanJoint (fun m a => if a = o m then 1 else 0) s = L.joint s o := by
  unfold meanJoint Modal.joint prodMass
  exact Finset.prod_congr rfl fun m _ => by simp

/-- A kind's likelihood is its marginal of the likelihood of the whole
observation. -/
theorem marginal_joint (s : S) (m : M) (a : Ok m) :
    marginal (L.joint s) m a = L.A m s a := by
  unfold marginal
  have := L.sum_joint_mul s m (fun b => if b = a then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this]
  simp

end Modal

variable {N : Type u} [Fintype N] [DecidableEq N] {Sf : N → Type u} [∀ f, Fintype (Sf f)]
  [∀ f, DecidableEq (Sf f)]

namespace FactorLink

variable (FL : FactorLink Ok Sf)

/-- The vector kind `m` receives from below; zero where no factor is linked
to it. -/
noncomputable def upKind (X : (∀ f, Sf f) → ℝ) (m : M) (o : Ok m) : ℝ :=
  match FL.ascendKind X m with
  | some v => v o
  | none => 0

/-- **The join for several kinds and factors.** A linked factor starts from
its link applied to the predicted outcome of its kind; a factor that is not
linked starts from its marginal of the lower level's own first-state belief
(`spm_MDP_VB_X.m:579–590`; `FactorLink.lowerTrial`). -/
noncomputable def join {S₂ : Type u} : Join (∀ m, Ok m) (∀ f, Sf f) S₂ (Σ m, Ok m) where
  descend := fun P q => FL.descendJoint (fun m => marginal P m) (marginal q)
  descend_nonneg := fun _ _ hP hq s =>
    FL.descendJoint_nonneg (fun m a => marginal_nonneg hP m a)
      (fun f a => marginal_nonneg hq f a) s
  descend_sum := fun P q hsum hq1 =>
    FL.descendJoint_sum (fun m => (marginal_sum P m).trans hsum)
      (fun f => (marginal_sum q f).trans hq1)
  up := fun X ω => FL.upKind X ω.1 ω.2
  kernel := fun A s ω => marginal (A s) ω.1 ω.2
  kernel_nonneg := fun _ hA s ω => marginal_nonneg (hA s) ω.1 ω.2

/-- **Reading through the join is the per-kind reading** of the vectors
passed up, where the upper likelihood is that of the whole observation. -/
theorem softLikelihood_join {S₂ : Type u} [Fintype S₂] [DecidableEq S₂] (L₂ : Modal S₂ Ok)
    (X : (∀ f, Sf f) → ℝ) (s : S₂) :
    softLikelihood ((FL.join (S₂ := S₂)).kernel L₂.joint) ((FL.join (S₂ := S₂)).up X) s =
      L₂.softJoint (FL.upKind X) s := by
  unfold softLikelihood Modal.softJoint softLikelihood
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun m _ => Finset.prod_congr rfl fun o _ => ?_
  show marginal (L₂.joint s) m o ^ FL.upKind X m o = _
  rw [L₂.marginal_joint s m o]

/-- A factor that is not linked starts from its marginal of the lower
level's own first-state belief, where that belief is a product over
factors. -/
theorem join_descend_of_not_linked (P : (∀ m, Ok m) → ℝ) (q : (∀ f, Sf f) → ℝ)
    (f : N) (h : FL.link f = none) :
    FL.descend (fun m => marginal P m) (marginal q) f = marginal q f :=
  FL.descend_of_not_linked _ _ f h

/-- A kind with no linked factor reads nothing: its vector is zero. -/
theorem upKind_of_not_linked (X : (∀ f, Sf f) → ℝ) (m : M)
    (h : ¬ ∃ f, ∃ l : Link (Ok m) (Sf f), FL.link f = some ⟨m, l⟩) (o : Ok m) :
    FL.upKind X m o = 0 := by
  unfold upKind
  rw [FL.ascendKind_of_not_linked X h]

/-- A kind with a linked factor reads that factor's marginal of the estimate
through its link. -/
theorem upKind_of_linked (X : (∀ f, Sf f) → ℝ) {m : M} {f : N}
    {l : Link (Ok m) (Sf f)} (h : FL.link f = some ⟨m, l⟩) (o : Ok m) :
    FL.upKind X m o = l.ascend (marginal X f) o := by
  unfold upKind
  rw [FL.ascendKind_of_linked X h]

end FactorLink

end DarkTower.AIF
