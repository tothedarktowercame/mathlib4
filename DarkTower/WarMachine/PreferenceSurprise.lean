import DarkTower.WarMachine.OutcomeModalities

/-!
# The composable planning quantity: the surprise of preferences

Tull, Kleiner & St Clere Smithe 2023 (futon2 refs `tull2023`), Corollary 38 with Proposition 37:
`e^{-G(π)}` approximates the policy-conditioned model updated by the preferences `C` taken as a soft
observation of future outcomes, and EFE is bounded above by, and approximately equal to, the
surprise of the preferences, `−log E_{o∼Q(o|π)} C(o)`. Their compositionality theorems (§9,
Thms 45-46) hold for free energy with any soft observation, so this is the quantity that composes
when open models are glued (M-cascade-live-causal, answers Q2).

This module states the parallel case and works one example:

* `prefSurprise q c := −log (∑ o, q o · c o)`, with `c` the preferences as an effect (values in
  `(0, 1]`).
* `prefSurprise_prod`: for two independent parts (a product prediction) and a product preference,
  the surprise of the whole is the sum of the parts' surprises. This is the parallel case of Tull et
  al.'s Theorem 46 for this quantity.
* `surprise_point`: for a certain prediction it is `−log c(o)`, the same value as the risk of a point
  prediction (`SelectionGainModality.riskSum_point`); EFE and the surprise of preferences differ only
  under uncertainty.

The example is the 11-23 tie (`~/notes/claude-14/causal/tie-cascades-causal-check-2026-11-25.md`):
two want clauses, "the ready count rises" and "the reason names a way", each Boolean; preferences
`1` for a met clause and `ε` for an unmet one, per clause. Each single-click option meets at most one
clause (the causal check showed the two cascades are d-separated from each other's clause).

* `matched_options_tie`: the two matched options (wait-on-first on the unblocking pick, serves-a-way on
  the placed-work pick) have equal surprise when the clauses are weighted equally: the tie.
* `asymmetric_preference_breaks_tie`: with different weights for the two clauses (`ε₁ ≠ ε₂`) they
  differ; the tie is a statement about the preferences, not about the cascades.
* `matched_beats_mismatched`: either matched option beats a mismatched one (which meets neither clause).
* Control, `correlated_surprise_ne_sum`: if the clauses are predicted to be met together or not at all,
  the surprise of the conjunction is not the sum of the clause surprises; composition needs
  independent parts.
-/

namespace DarkTower.WarMachine.PreferenceSurprise

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.OutcomeModalities

noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The surprise of preferences `c` under the prediction `q`. -/
def prefSurprise (q : ProbabilityKernel Unit A) (c : A → ℝ) : ℝ :=
  - Real.log (∑ a, q.mass () a * c a)

/-- **Parallel composition.** Independent parts, product preference: surprises add. -/
theorem prefSurprise_prod (q₁ : ProbabilityKernel Unit A) (q₂ : ProbabilityKernel Unit B)
    (c₁ : A → ℝ) (c₂ : B → ℝ)
    (h₁ : 0 < ∑ a, q₁.mass () a * c₁ a) (h₂ : 0 < ∑ b, q₂.mass () b * c₂ b) :
    prefSurprise (prodKernel q₁ q₂) (fun ab => c₁ ab.1 * c₂ ab.2) =
      prefSurprise q₁ c₁ + prefSurprise q₂ c₂ := by
  unfold prefSurprise
  have hsplit : ∑ ab : A × B, (prodKernel q₁ q₂).mass () ab * (c₁ ab.1 * c₂ ab.2) =
      (∑ a, q₁.mass () a * c₁ a) * (∑ b, q₂.mass () b * c₂ b) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    simp only [prodKernel_mass]; ring
  rw [hsplit, Real.log_mul h₁.ne' h₂.ne']
  ring

theorem sum_point {X : Type*} [Fintype X] [DecidableEq X] (x : X) (f : X → ℝ) :
    ∑ a, (point x).mass () a * f a = f x := by
  rw [Finset.sum_eq_single x]
  · simp [point, finiteKernel]
  · intro b _ hb; simp [point, finiteKernel, hb]
  · simp

/-- For a certain prediction the surprise is `−log c(o)`. -/
theorem surprise_point {X : Type*} [Fintype X] [DecidableEq X] (x : X) (c : X → ℝ) :
    prefSurprise (point x) c = - Real.log (c x) := by
  unfold prefSurprise; rw [sum_point]

/-! ## The 11-23 tie -/

/-- Per-clause preference: `1` if the clause is met, `ε` if not. -/
def clausePref (ε : ℝ) : Bool → ℝ := fun met => if met then 1 else ε

/-- An option's surprise: two independent clauses, each predicted with certainty. -/
def optionSurprise (ε₁ ε₂ : ℝ) (ready reason : Bool) : ℝ :=
  prefSurprise (prodKernel (point ready) (point reason))
    (fun ab => clausePref ε₁ ab.1 * clausePref ε₂ ab.2)

theorem optionSurprise_eq (ε₁ ε₂ : ℝ) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (ready reason : Bool) :
    optionSurprise ε₁ ε₂ ready reason =
      - Real.log (clausePref ε₁ ready) - Real.log (clausePref ε₂ reason) := by
  have hp : ∀ (ε : ℝ), 0 < ε → ∀ b, 0 < clausePref ε b := by
    intro ε hε b; cases b <;> simp [clausePref, hε]
  unfold optionSurprise
  rw [prefSurprise_prod _ _ _ _ (by rw [sum_point]; exact hp ε₁ hε₁ ready)
      (by rw [sum_point]; exact hp ε₂ hε₂ reason), surprise_point, surprise_point]
  ring

/-- **The tie:** with equal clause weights the two matched options have equal surprise. -/
theorem matched_options_tie (ε : ℝ) (hε : 0 < ε) :
    optionSurprise ε ε true false = optionSurprise ε ε false true := by
  rw [optionSurprise_eq ε ε hε hε, optionSurprise_eq ε ε hε hε]
  simp [clausePref]

/-- **Preferences break it:** different clause weights separate the matched options. -/
theorem asymmetric_preference_breaks_tie (ε₁ ε₂ : ℝ) (h₁ : 0 < ε₁) (h₂ : 0 < ε₂)
    (hne : ε₁ ≠ ε₂) :
    optionSurprise ε₁ ε₂ true false ≠ optionSurprise ε₁ ε₂ false true := by
  rw [optionSurprise_eq ε₁ ε₂ h₁ h₂, optionSurprise_eq ε₁ ε₂ h₁ h₂]
  simp only [clausePref, if_true, Bool.false_eq_true, if_false, Real.log_one]
  intro h
  apply hne
  have : Real.log ε₂ = Real.log ε₁ := by linarith
  exact (Real.log_injOn_pos (Set.mem_Ioi.mpr h₂) (Set.mem_Ioi.mpr h₁) this).symm

/-- **A matched option beats a mismatched one** (which meets neither clause), when an unmet
clause is less preferred than a met one. -/
theorem matched_beats_mismatched (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    optionSurprise ε ε true false < optionSurprise ε ε false false := by
  rw [optionSurprise_eq ε ε hε hε, optionSurprise_eq ε ε hε hε]
  simp only [clausePref, if_true, Bool.false_eq_true, if_false, Real.log_one]
  have : Real.log ε < 0 := Real.log_neg hε hε1
  linarith

/-! ## Control: correlated parts do not compose

Composition needs independent parts. If the two clauses are predicted to be met together or not at
all (half and half), the surprise of the conjunction is not the sum of the clause surprises. -/

/-- Half on (met, met), half on (unmet, unmet). -/
def correlated : ProbabilityKernel Unit (Bool × Bool) :=
  finiteKernel (fun _ ab => if ab.1 = ab.2 then 1 / 2 else 0)
    (by intro _ ab; by_cases h : ab.1 = ab.2 <;> simp [h])
    (by intro _; simp [Fintype.sum_prod_type])

/-- Its marginal on either clause: met with probability one half. -/
def half : ProbabilityKernel Unit Bool :=
  finiteKernel (fun _ _ => 1 / 2) (by intros; norm_num) (by intro _; simp)

theorem correlated_surprise_ne_sum :
    prefSurprise correlated (fun ab => clausePref (1 / 2) ab.1 * clausePref (1 / 2) ab.2) ≠
      prefSurprise half (clausePref (1 / 2)) + prefSurprise half (clausePref (1 / 2)) := by
  unfold prefSurprise
  have h1 : ∑ ab : Bool × Bool, correlated.mass () ab *
      (clausePref (1 / 2) ab.1 * clausePref (1 / 2) ab.2) = 5 / 8 := by
    simp [correlated, finiteKernel, Fintype.sum_prod_type, clausePref]; norm_num
  have h2 : ∑ b : Bool, half.mass () b * clausePref (1 / 2) b = 3 / 4 := by
    simp [half, finiteKernel, clausePref]; norm_num
  rw [h1, h2]
  intro h
  have : Real.log (5 / 8) = Real.log ((3 / 4) * (3 / 4)) := by
    rw [Real.log_mul (by norm_num) (by norm_num)]; linarith
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 5 / 8))
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 3 / 4 * (3 / 4))) this
  norm_num at this

end
end DarkTower.WarMachine.PreferenceSurprise
