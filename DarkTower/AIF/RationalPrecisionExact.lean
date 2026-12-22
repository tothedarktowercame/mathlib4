import DarkTower.AIF.PrecisionFirstRoot
import DarkTower.AIF.RationalCheck
import DarkTower.AIF.StepRecordPrecision

/-! # Rational certificate for the exact first-root precision route

This file is deliberately not wired into `QRunValid`.  `ExactRouteRecord`
projects the relevant fields from a `QStepRecord` and records the finite
F/G class table used by the exact route.  Only `Live` policies (finite F and
positive E) enter W. `none` in `fValue` and in the step's recorded `F` means
`⊤`; such a row is always zero in W.

The rational check proves that the stored table is the supported habit mass,
that its classes agree with the recorded F and G values, that every 2×2 minor
vanishes, that a finite-F row is inhabited, and that β is β_prior.
-/

namespace DarkTower.AIF

open scoped BigOperators
open Finset
open DarkTower.WarMachine DarkTower.WarMachine.PolicyRollout

/-- The projection of a rational step needed by the exact precision route. -/
structure ExactRouteRecord (nP nS nO nU H nF nG : ℕ) where
  step : QStepRecord nP nS nO nU H
  fClass : Fin nP → Fin nF
  gClass : Fin nP → Fin nG
  fValue : Fin nF → Option ℚ
  gValue : Fin nG → ℚ
  W : Fin nF → Fin nG → ℚ

namespace ExactRouteRecord

variable {nP nS nO nU H nF nG : ℕ}
  (r : ExactRouteRecord nP nS nO nU H nF nG)

private theorem temperature_ext (a b : PolicyPrecision.PolicyTemperature)
    (h : a.beta = b.beta) : a = b := by
  cases a with
  | mk av ah =>
    cases b with
    | mk bv bh =>
      dsimp at h
      cases h
      rfl

/-- The class table read over the reals. -/
def realW (k : Fin nF) (g : Fin nG) : ℝ := r.W k g

/-- The F multiplier for a class; the `⊤` class contributes zero. -/
noncomputable def fFactor (k : Fin nF) : ℝ :=
  match r.fValue k with
  | some f => Real.exp (-(f : ℝ))
  | none => 0

/-- The exact-route proportionality constant
`(Σ_k a_k exp (-F_k)) / (Σ_k a_k)`, with `a_k` the row mass. -/
noncomputable def kappa : ℝ :=
  (∑ k, ∑ g, r.fFactor k * r.realW k g) /
    (∑ k, ∑ g, r.realW k g)

/-- Habit mass in a cell, restricted to `Live`: finite F and positive E.
G of a non-Live policy is deliberately absent from the table. -/
def cellMass (k : Fin nF) (g : Fin nG) : ℚ :=
  ∑ p ∈ univ.filter (fun p => (r.step.F p).value.isSome ∧
      0 < (r.step.E p).value ∧ r.fClass p = k ∧ r.gClass p = g),
    (r.step.E p).value

/-- The decidable exact-route certificate. -/
def Valid : Prop :=
  (∀ p, 0 ≤ (r.step.E p).value) ∧
  (∀ p, (r.step.F p).value = r.fValue (r.fClass p)) ∧
  (∀ p, r.step.G p = r.gValue (r.gClass p)) ∧
  (∀ k g, r.W k g = r.cellMass k g) ∧
  (∀ k k' g g', r.W k g * r.W k' g' = r.W k g' * r.W k' g) ∧
  (∃ k, (r.fValue k).isSome ∧ ∃ g, 0 < r.W k g) ∧
  r.step.beta = r.step.beta0

instance : Decidable r.Valid := by unfold Valid cellMass; infer_instance

/-- A valid exact-route certificate records the prior temperature itself. -/
theorem beta_eq (hvalid : r.Valid) : r.step.beta = r.step.beta0 :=
  hvalid.2.2.2.2.2.2

end ExactRouteRecord

/-! ## The missing rank-one marginal lemma -/

/-- A nonnegative table with vanishing 2×2 minors gives proportional column
marginals after arbitrary row weighting.  The proportionality constant is
the weighted total divided by the unweighted total. -/
theorem rankOne_proportional_marginals {nF nG : ℕ}
    (W : Fin nF → Fin nG → ℝ) (a : Fin nF → ℝ)
    (hW : ∀ k g, 0 ≤ W k g)
    (hminor : ∀ k k' g g', W k g * W k' g' = W k g' * W k' g)
    (k₀ : Fin nF) (g₀ : Fin nG) (hw : 0 < W k₀ g₀) :
    let total := ∑ k, ∑ g, W k g
    let weightedTotal := ∑ k, ∑ g, a k * W k g
    ∀ g, (∑ k, a k * W k g) =
      (weightedTotal / total) * ∑ k, W k g := by
  dsimp
  let C : Fin nG → ℝ := fun g => ∑ k, W k g
  let U : Fin nG → ℝ := fun g => ∑ k, a k * W k g
  have hC0 : 0 < C g₀ := by
    apply Finset.sum_pos'
    · intro k _; exact hW k g₀
    · exact ⟨k₀, mem_univ _, hw⟩
  have hcol (g : Fin nG) : W k₀ g₀ * C g = W k₀ g * C g₀ := by
    simp only [C, mul_sum]
    apply sum_congr rfl
    intro k _
    exact hminor k₀ k g₀ g
  have hweighted (g : Fin nG) : W k₀ g₀ * U g = W k₀ g * U g₀ := by
    simp only [U, mul_sum]
    apply sum_congr rfl
    intro k _
    calc
      W k₀ g₀ * (a k * W k g) = a k * (W k₀ g₀ * W k g) := by ring
      _ = a k * (W k₀ g * W k g₀) := by rw [hminor k₀ k g₀ g]
      _ = W k₀ g * (a k * W k g₀) := by ring
  have hcross (g : Fin nG) : C g₀ * U g = U g₀ * C g := by
    apply (mul_left_cancel₀ hw.ne')
    calc
      W k₀ g₀ * (C g₀ * U g) = C g₀ * (W k₀ g₀ * U g) := by ring
      _ = C g₀ * (W k₀ g * U g₀) := by rw [hweighted g]
      _ = U g₀ * (W k₀ g * C g₀) := by ring
      _ = U g₀ * (W k₀ g₀ * C g) := by rw [hcol g]
      _ = W k₀ g₀ * (U g₀ * C g) := by ring
  have htot : C g₀ * (∑ g, U g) = U g₀ * (∑ g, C g) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun g _ => hcross g
  have htotal_pos : 0 < ∑ g, C g := by
    apply Finset.sum_pos'
    · intro g _
      exact Finset.sum_nonneg fun k _ => hW k g
    · exact ⟨g₀, mem_univ _, hC0⟩
  intro g
  have hkappa : (∑ g, U g) / (∑ g, C g) = U g₀ / C g₀ := by
    apply (div_eq_div_iff htotal_pos.ne' hC0.ne').2
    nlinarith [htot]
  rw [show (∑ k, a k * W k g) = U g by rfl,
    show (∑ k, ∑ g, a k * W k g) = ∑ g, U g by
      simp only [U]; rw [sum_comm],
    show (∑ k, ∑ g, W k g) = ∑ g, C g by
      simp only [C]; rw [sum_comm], hkappa]
  apply (mul_left_cancel₀ hC0.ne')
  calc
    C g₀ * U g = U g₀ * C g := hcross g
    _ = C g₀ * ((U g₀ / C g₀) * C g) := by field_simp

/-! ## Soundness against the soft turn -/

namespace ExactRouteRecord

open DarkTower.AIF.Trial

variable {nP nS nO nU H nF nG : ℕ}
  (r : ExactRouteRecord nP nS nO nU H nF nG)

/-- **Vanishing minors in a valid exact-route record imply proportional
G-class marginals**, with the exact-route κ.  This is the class-table form of
the proportional-marginals hypothesis used by
`precisionErrorFrom_eq_of_marginals`. -/
theorem proportional_class_marginals (hvalid : r.Valid) :
    ∀ g, (∑ k, r.fFactor k * r.realW k g) =
      r.kappa * ∑ k, r.realW k g := by
  rcases hvalid with ⟨hE, -, -, hmass, hminor, hfinite, -⟩
  have hW : ∀ k g, 0 ≤ r.realW k g := by
    intro k g
    rw [realW, hmass]
    exact_mod_cast Finset.sum_nonneg (fun p hp => hE p)
  obtain ⟨k₀, -, g₀, hg₀⟩ := hfinite
  have hg₀' : 0 < r.realW k₀ g₀ := by
    change (0 : ℝ) < (r.W k₀ g₀ : ℝ)
    exact_mod_cast hg₀
  have hminor' : ∀ k k' g g',
      r.realW k g * r.realW k' g' = r.realW k g' * r.realW k' g := by
    intro k k' g g'
    change (r.W k g : ℝ) * (r.W k' g' : ℝ) =
      (r.W k g' : ℝ) * (r.W k' g : ℝ)
    exact_mod_cast hminor k k' g g'
  simpa only [kappa] using
    (rankOne_proportional_marginals r.realW r.fFactor hW hminor' k₀ g₀ hg₀')

/-- The inhabited finite-F row makes the exact-route κ strictly positive. -/
theorem kappa_pos (hvalid : r.Valid) : 0 < r.kappa := by
  rcases hvalid with ⟨hE, -, -, hmass, -, hfinite, -⟩
  have hW : ∀ k g, 0 ≤ r.realW k g := by
    intro k g
    rw [realW, hmass]
    exact_mod_cast Finset.sum_nonneg (fun p hp => hE p)
  obtain ⟨k₀, hk₀, g₀, hg₀⟩ := hfinite
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hk₀
  have hfactor : 0 < r.fFactor k₀ := by
    simp [fFactor, hf, Real.exp_pos]
  have hfactor_nonneg : ∀ k, 0 ≤ r.fFactor k := by
    intro k
    cases h : r.fValue k with
    | none => simp [fFactor, h]
    | some f => simpa [fFactor, h] using (Real.exp_pos (-(f : ℝ))).le
  have hg₀' : 0 < r.realW k₀ g₀ := by
    change (0 : ℝ) < (r.W k₀ g₀ : ℝ)
    exact_mod_cast hg₀
  have hden : 0 < ∑ k, ∑ g, r.realW k g := by
    apply Finset.sum_pos'
    · intro k _; exact Finset.sum_nonneg fun g _ => hW k g
    · refine ⟨k₀, mem_univ _, ?_⟩
      apply Finset.sum_pos'
      · intro g _; exact hW k₀ g
      · exact ⟨g₀, mem_univ _, hg₀'⟩
  have hnum : 0 < ∑ k, ∑ g, r.fFactor k * r.realW k g := by
    apply Finset.sum_pos'
    · intro k _
      apply Finset.sum_nonneg
      intro g _
      exact mul_nonneg (hfactor_nonneg k) (hW k g)
    · refine ⟨k₀, mem_univ _, ?_⟩
      apply Finset.sum_pos'
      · intro g _; exact mul_nonneg hfactor.le (hW k₀ g)
      · exact ⟨g₀, mem_univ _, mul_pos hfactor hg₀'⟩
  exact div_pos hnum hden

/-- Soundness of the exact route.  `hmarginals` is the explicit bridge from
the rational class table to the soft trial's policy-fiber sums; constructing
that bridge requires the policy enumeration and the recorded `bel`/`F`, which
are intentionally not duplicated in this certificate. -/
theorem sound {S O U : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype U] {T : ℕ}
    (x : Trial S O U T) (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (t : ℕ)
    (β : PolicyPrecision.PolicyTemperature)
    (hvalid : r.Valid) (hF : ∀ π, F π t ≠ ⊥)
    (hbridge :
      (∀ g, (∑ k, r.fFactor k * r.realW k g) =
        r.kappa * ∑ k, r.realW k g) →
      ∀ y,
      ∑ π ∈ univ.filter (fun π => x.gReal bel t π = y),
          x.posteriorWeight bel F t π =
        r.kappa * ∑ π ∈ univ.filter (fun π => x.gReal bel t π = y),
          x.priorWeight bel t π)
    (hβprior : β.beta = (r.step.beta : ℝ))
    (hrecordPrior : x.betaPrior.beta = (r.step.beta0 : ℝ)) :
    x.SettledFromPrior bel F β t := by
  have hβ : β = x.betaPrior := by
    apply temperature_ext
    rw [hβprior, hvalid.2.2.2.2.2.2, hrecordPrior]
  have hmarginals := hbridge (r.proportional_class_marginals hvalid)
  exact ((x.settledFromPrior_iff_of_marginals bel F t hF r.kappa
    (r.kappa_pos hvalid).ne' hmarginals β).2 hβ)

end ExactRouteRecord

/-! ## Four computed fixtures -/

namespace RationalPrecisionExactFixtures

def baseStep : QStepRecord 4 1 1 1 1 where
  step := 0
  A := ![![1]]
  B := ![![![1]]]
  D := ![1]
  W := ![![0]]
  C := ![![1], ![1]]
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ _ => 0
  obs := 0
  priorUnder := fun _ => some ![1]
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some ![1]
  F := ![⟨some 0, .computed⟩, ⟨some 0, .computed⟩,
    ⟨none, .computed⟩, ⟨none, .computed⟩]
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := ![0, 1, 1, 0]
  logPosterior := fun _ => some 0
  posterior := fun _ => 1 / 4
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1 / 4
  beta := 1
  stateEstimate := ![1]
  action := none
  handedDown := none
  handedFirst := none

def pass : ExactRouteRecord 4 1 1 1 1 2 2 where
  step := baseStep
  fClass := ![0, 0, 1, 1]
  gClass := ![0, 1, 1, 0]
  fValue := ![some 0, none]
  gValue := ![0, 1]
  W := ![![1, 1], ![0, 0]]

def rankTwo : ExactRouteRecord 4 1 1 1 1 2 2 where
  step := { baseStep with F := ![⟨some 0, .computed⟩, ⟨some 0, .computed⟩,
    ⟨some 1, .computed⟩, ⟨some 1, .computed⟩] }
  fClass := ![0, 0, 1, 1]
  gClass := ![0, 1, 1, 1]
  fValue := ![some 0, some 1]
  gValue := ![0, 1]
  W := ![![1, 1], ![0, 2]]

def wrongBeta : ExactRouteRecord 4 1 1 1 1 2 2 :=
  { pass with step := { baseStep with beta := 2 } }

def wrongW : ExactRouteRecord 4 1 1 1 1 2 2 :=
  { pass with W := ![![2, 1], ![0, 0]] }

/-- A ruled-out policy's G and class can change without entering W. -/
def topMassIgnored : ExactRouteRecord 4 1 1 1 1 2 2 where
  step := { baseStep with G := ![0, 1, 0, 0] }
  fClass := ![0, 0, 1, 1]
  gClass := ![0, 1, 0, 0]
  fValue := ![some 0, none]
  gValue := ![0, 1]
  W := ![![1, 1], ![0, 0]]

theorem pass_accepts : pass.Valid := by decide +kernel
theorem rankTwo_refuses : ¬rankTwo.Valid := by decide +kernel
theorem wrongBeta_refuses : ¬wrongBeta.Valid := by decide +kernel
theorem wrongW_refuses : ¬wrongW.Valid := by decide +kernel
theorem topMassIgnored_accepts : topMassIgnored.Valid := by decide +kernel

end RationalPrecisionExactFixtures

end DarkTower.AIF
