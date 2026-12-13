import DarkTower.AIF.DeepLink
import DarkTower.AIF.Modalities

/-!
# The link between two levels, per lower factor

`DeepLink.Link` joins one upper outcome type to one lower state type. With
several kinds of upper outcome and several lower state factors
(`Modalities`), the reference's link is a table from lower factors to upper
kinds (`MDP.link(f, g)`, Friston et al. 2017, "Deep temporal models"). This
module states it (diagram queue DQ1, criterion 7, `futon2 wm-defproject.clj`).

* `FactorLink`: each lower factor `f` is linked to **at most one** upper kind,
  through a `Link` from that kind's outcomes to that factor's states; or it
  is not linked.
* `FactorLink.descend`: the lower level's first-state belief for factor `f`.
  A linked factor takes the link applied to the upper level's predicted
  outcome of its kind. A factor that is not linked takes its own first-state
  belief `D f`.
* `FactorLink.descendJoint`: the lower first-state belief over all factors,
  the product of the per-factor beliefs. It is a distribution.
* `marginal`, `FactorLink.ascend`: what a linked factor passes up is the link
  applied to that factor's **marginal** of the lower level's estimate of its
  first state.

## Declared

* **Correlation between lower factors is not passed up.** `ascend` reads the
  estimate only through the factor's marginal (`ascend_congr`), so two
  estimates with the same marginals pass up the same thing, whatever they say
  about how the factors go together. For a product estimate nothing is lost
  (`marginal_prodMass`).
* **Correlation between upper kinds is not passed down.** `descend` reads the
  predicted outcome of each kind separately, and the lower first-state belief
  is a product over factors.
* An upper kind that no lower factor is linked to receives nothing from
  below; a run of two levels must give that kind its outcome some other way.
  Several lower factors linked to the same upper kind each pass up an outcome
  vector for it; how those combine is not stated here (the soft likelihood of
  `SoftPerception` multiplies them).
* A stopping test for a lower run (DQ4) is to read these linked factors only.
* This is not yet used by `DeepTrial.DeepRun`, which has one kind and one
  factor.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.AIF

open scoped BigOperators
open Modalities

variable {M : Type*} {O₂ : M → Type*} [∀ m, Fintype (O₂ m)]
variable {N : Type*} [Fintype N] [DecidableEq N] {Sf : N → Type*} [∀ f, Fintype (Sf f)]

/-- The marginal of a mass over all factors in factor `f`. -/
def marginal [∀ f, DecidableEq (Sf f)] (X : (∀ f, Sf f) → ℝ) (f : N) (a : Sf f) : ℝ :=
  ∑ s, if s f = a then X s else 0

theorem marginal_nonneg [∀ f, DecidableEq (Sf f)] {X : (∀ f, Sf f) → ℝ} (hX : ∀ s, 0 ≤ X s)
    (f : N) (a : Sf f) : 0 ≤ marginal X f a :=
  Finset.sum_nonneg fun s _ => by split_ifs <;> simp [hX s]

/-- A marginal has the mass of the whole. -/
theorem marginal_sum [∀ f, DecidableEq (Sf f)] (X : (∀ f, Sf f) → ℝ) (f : N) :
    ∑ a, marginal X f a = ∑ s, X s := by
  unfold marginal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp

/-- The marginal of a product of distributions is its factor. -/
theorem marginal_prodMass [∀ f, DecidableEq (Sf f)] (p : ∀ f, Sf f → ℝ)
    (h1 : ∀ f, ∑ a, p f a = 1) (f : N) (a : Sf f) :
    marginal (prodMass p) f a = p f a := by
  unfold marginal
  have := sum_prodMass_mul p h1 f (fun b => if b = a then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rw [this]
  simp

/-- **The link per lower factor**: each lower factor is linked to at most one
upper kind, or to none. -/
structure FactorLink {M : Type*} (O₂ : M → Type*) {N : Type*} (Sf : N → Type*)
    [∀ f, Fintype (Sf f)] where
  link : ∀ f, Option (Σ m, Link (O₂ m) (Sf f))

namespace FactorLink

variable (L : FactorLink O₂ Sf)

/-- **Descending.** The first-state belief of lower factor `f`: through its
link from the predicted upper outcome of its kind; its own `D f` where it is
not linked. -/
def descend (P : ∀ m, O₂ m → ℝ) (D : ∀ f, Sf f → ℝ) (f : N) : Sf f → ℝ :=
  match L.link f with
  | some ⟨m, l⟩ => l.descend (P m)
  | none => D f

/-- A factor that is not linked starts from its own first-state belief. -/
theorem descend_of_not_linked (P : ∀ m, O₂ m → ℝ) (D : ∀ f, Sf f → ℝ) (f : N)
    (h : L.link f = none) : L.descend P D f = D f := by
  simp [descend, h]

/-- A linked factor takes the link applied to the predicted outcome of its
kind. -/
theorem descend_of_linked (P : ∀ m, O₂ m → ℝ) (D : ∀ f, Sf f → ℝ) (f : N) (m : M)
    (l : Link (O₂ m) (Sf f)) (h : L.link f = some ⟨m, l⟩) :
    L.descend P D f = l.descend (P m) := by
  simp [descend, h]

theorem descend_nonneg {P : ∀ m, O₂ m → ℝ} (hP : ∀ m o, 0 ≤ P m o) {D : ∀ f, Sf f → ℝ}
    (hD : ∀ f s, 0 ≤ D f s) (f : N) (s : Sf f) : 0 ≤ L.descend P D f s := by
  rcases h : L.link f with _ | ⟨m, l⟩
  · rw [L.descend_of_not_linked P D f h]; exact hD f s
  · rw [L.descend_of_linked P D f m l h]; exact l.descend_nonneg (P m) (hP m) s

/-- Each factor's first-state belief is a distribution, where each kind's
predicted outcome and each factor's own first-state belief are. -/
theorem descend_sum {P : ∀ m, O₂ m → ℝ} (hP : ∀ m, ∑ o, P m o = 1) {D : ∀ f, Sf f → ℝ}
    (hD : ∀ f, ∑ s, D f s = 1) (f : N) : ∑ s, L.descend P D f s = 1 := by
  rcases h : L.link f with _ | ⟨m, l⟩
  · rw [L.descend_of_not_linked P D f h]; exact hD f
  · rw [L.descend_of_linked P D f m l h, l.descend_sum, hP m]

/-- The lower level's first-state belief over all its factors: the product of
the per-factor beliefs. -/
def descendJoint (P : ∀ m, O₂ m → ℝ) (D : ∀ f, Sf f → ℝ) (s : ∀ f, Sf f) : ℝ :=
  prodMass (L.descend P D) s

theorem descendJoint_nonneg {P : ∀ m, O₂ m → ℝ} (hP : ∀ m o, 0 ≤ P m o)
    {D : ∀ f, Sf f → ℝ} (hD : ∀ f s, 0 ≤ D f s) (s : ∀ f, Sf f) :
    0 ≤ L.descendJoint P D s :=
  prodMass_nonneg (fun f a => L.descend_nonneg hP hD f a) s

/-- The lower first-state belief is a distribution. -/
theorem descendJoint_sum {P : ∀ m, O₂ m → ℝ} (hP : ∀ m, ∑ o, P m o = 1)
    {D : ∀ f, Sf f → ℝ} (hD : ∀ f, ∑ s, D f s = 1) :
    ∑ s, L.descendJoint P D s = 1 :=
  sum_prodMass _ (L.descend_sum hP hD)

/-- **Ascending.** What a linked lower factor passes up: the upper kind it is
linked to, and the outcome vector for that kind, read through the link from
the factor's marginal of the estimate `X` of the lower first state. `none`
for a factor that is not linked. -/
def ascend [∀ f, DecidableEq (Sf f)] (X : (∀ f, Sf f) → ℝ) (f : N) :
    Option (Σ m, O₂ m → ℝ) :=
  (L.link f).map fun ml => ⟨ml.1, ml.2.ascend (marginal X f)⟩

/-- **Only the marginal goes up.** Two estimates with the same marginal in
factor `f` pass up the same thing from `f`, whatever they say about how the
factors go together. -/
theorem ascend_congr [∀ f, DecidableEq (Sf f)] {X Y : (∀ f, Sf f) → ℝ} (f : N)
    (h : marginal X f = marginal Y f) : L.ascend X f = L.ascend Y f := by
  simp only [ascend, h]

/-- For an estimate that is a product over factors, a linked factor passes up
its own factor of the estimate through its link. -/
theorem ascend_prodMass [∀ f, DecidableEq (Sf f)] (p : ∀ f, Sf f → ℝ)
    (h1 : ∀ f, ∑ a, p f a = 1) (f : N) :
    L.ascend (prodMass p) f = (L.link f).map fun ml => ⟨ml.1, ml.2.ascend (p f)⟩ := by
  have : marginal (prodMass p) f = p f := funext fun a => marginal_prodMass p h1 f a
  simp only [ascend, this]

/-- A factor that is not linked passes nothing up. -/
theorem ascend_of_not_linked [∀ f, DecidableEq (Sf f)]
    (X : (∀ f, Sf f) → ℝ) (f : N) (h : L.link f = none) : L.ascend X f = none := by
  simp [ascend, h]

end FactorLink

end DarkTower.AIF
