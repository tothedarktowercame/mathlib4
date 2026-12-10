import DarkTower.WarMachine.WantFreeEnergy
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# The want scorer's acceptance chance, want term and score

The want path scores a cascade from its rows and the patterns recruited for each row.
This module states what those numbers are.

Literature (futon2 `holes/labs/wm-contract/refs/`):

* Counts to a chance. parr2022.txt, eq. (7.10) and the text after it (lines 7223–7265): "Dirichlet
  distributions are parameterized by counts (or pseudo-counts) ... Dividing by the sum of the
  elements in the column (total number of observations or pseudo-observations) gives the
  probability of each outcome given that state." A pattern's chance of standing is
  `PatternTheta.thetaOf`, successes over total, pseudo-counts included.
* The pragmatic term. parr2022.txt eq. (2.6) (lines 1776–1782) and dacosta2020.txt eq. (50)
  (lines 1483–1487): the term is taken over the predicted outcomes `Q(o|π)` against a preference
  over outcomes. Here the outcomes are two (accepted, not accepted) and the term is
  `WantFreeEnergy.wantTerm`.
* Novelty. dacosta2020.txt eq. (58) (lines 1555–1562): `W := ½ (a⁻¹ − a₀⁻¹)`. The novelty used
  here is `PatternThetaNovelty.novelty`, already in the tree; how it relates to (58) is that
  module's subject, not restated here.

No passage was found (search recorded in futon2
`~/storage/cascade-live/wm-conformance/pre-click-packets/kimi-lean-lit-want-scorer-report.md`) for
three things this module takes as the model's own choices:

* that a cascade is accepted when every row has a standing pattern and patterns stand
  independently (the refs factorise over time steps and modalities, not over patterns);
* the prior pseudo-counts `(1, 1)` (`PatternTheta.controlReading`);
* what an exact tie between two scores should do.

Contents:

* `standMass`, `acceptanceChance`: the chance that every row has a standing pattern.
* `acceptanceChance_eq_inclusion_exclusion`: the sum over sets of rows that the scorer computes.
* `acceptancePrediction`, `terminalAcceptanceWant`, `acceptance_chance_value`: the two-outcome
  prediction and its chance `1/23 + 10q/23` under the terminal preference 55/115, 5/115.
* `wantScore`: want term minus novelty.
* Worked values at the prior `(1, 1)`, and a tie.
-/

namespace DarkTower.WarMachine.WantCascadeAcceptance

open Finset
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.WantFreeEnergy
open DarkTower.WarMachine

section Chance

variable {P R : Type*} [Fintype P] [DecidableEq P]

/-- The chance that exactly the patterns in `S` stand, each pattern `p` standing with chance
`θ p` independently of the others. -/
def standMass (θ : P → ℚ) (S : Finset P) : ℚ := ∏ p, if p ∈ S then θ p else 1 - θ p

/-- The standing sets that leave row `r` without a standing pattern. -/
def unserved (rows : R → Finset P) (r : R) : Finset (Finset P) :=
  univ.filter fun S => Disjoint (rows r) S

/-- The standing sets under which every row in `rs` has a standing pattern. -/
def acceptedSets (rs : Finset R) (rows : R → Finset P) : Finset (Finset P) :=
  rs.inf fun r => (unserved rows r)ᶜ

/-- The chance that every row in `rs` has a standing pattern. -/
def acceptanceChance (rs : Finset R) (rows : R → Finset P) (θ : P → ℚ) : ℚ :=
  ∑ S ∈ acceptedSets rs rows, standMass θ S

theorem mem_acceptedSets (rs : Finset R) (rows : R → Finset P) (S : Finset P) :
    S ∈ acceptedSets rs rows ↔ ∀ r ∈ rs, ∃ p ∈ rows r, p ∈ S := by
  simp [acceptedSets, unserved, Finset.mem_inf, Finset.not_disjoint_iff]

/-- The standing sets in which no pattern of `U` stands have total chance `∏ p ∈ U, (1 − θ p)`. -/
theorem sum_standMass_disjoint (θ : P → ℚ) (U : Finset P) :
    ∑ S ∈ univ.filter (fun S : Finset P => Disjoint U S), standMass θ S = ∏ p ∈ U, (1 - θ p) := by
  have hfilter : (univ.filter fun S : Finset P => Disjoint U S) = Uᶜ.powerset := by
    ext S
    simp [Finset.subset_compl_iff_disjoint_left]
  rw [hfilter]
  have hone : ∑ S ∈ Uᶜ.powerset, (∏ p ∈ S, θ p) * ∏ p ∈ Uᶜ \ S, (1 - θ p) = 1 := by
    rw [← Finset.prod_add]
    simp
  have hterm : ∀ S ∈ Uᶜ.powerset,
      standMass θ S = ((∏ p ∈ S, θ p) * ∏ p ∈ Uᶜ \ S, (1 - θ p)) * ∏ p ∈ U, (1 - θ p) := by
    intro S hS
    have hSU : S ⊆ Uᶜ := Finset.mem_powerset.mp hS
    have hdisj : Disjoint (Uᶜ \ S) U := by
      rw [Finset.disjoint_left]
      intro p hp hpU
      exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hp).1) hpU
    have hcompl : Sᶜ = (Uᶜ \ S) ∪ U := by
      ext p
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · intro hp
        by_cases hpU : p ∈ U
        · exact Or.inr hpU
        · exact Or.inl ⟨hpU, hp⟩
      · rintro (⟨_, hp⟩ | hpU)
        · exact hp
        · intro hpS
          exact (Finset.mem_compl.mp (hSU hpS)) hpU
    unfold standMass
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      show (univ.filter fun p => p ∉ S) = Sᶜ by ext p; simp, hcompl,
      Finset.prod_union hdisj, mul_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hone, one_mul]

/-- The standing sets have total chance 1. -/
theorem sum_standMass (θ : P → ℚ) : ∑ S : Finset P, standMass θ S = 1 := by
  simpa using sum_standMass_disjoint θ (∅ : Finset P)

/-- **Inclusion and exclusion over rows.** The acceptance chance is the sum, over sets `t` of
rows, of `(−1)^|t|` times the chance that no pattern of any row in `t` stands. This is the sum
`futon2.aif.want-cascade-acceptance/acceptance-chance` computes. -/
theorem acceptanceChance_eq_inclusion_exclusion (rs : Finset R) (rows : R → Finset P)
    (θ : P → ℚ) :
    acceptanceChance rs rows θ =
      ∑ t ∈ rs.powerset, (-1 : ℚ) ^ #t * ∏ p ∈ t.biUnion rows, (1 - θ p) := by
  unfold acceptanceChance acceptedSets
  rw [Finset.inclusion_exclusion_sum_inf_compl]
  apply Finset.sum_congr rfl
  intro t _
  have hinf : t.inf (unserved rows) = univ.filter fun S : Finset P => Disjoint (t.biUnion rows) S := by
    ext S
    simp [unserved, Finset.mem_inf, Finset.disjoint_biUnion_left]
  rw [hinf, sum_standMass_disjoint]
  simp [zsmul_eq_mul]

theorem standMass_nonneg (θ : P → ℚ) (h0 : ∀ p, 0 ≤ θ p) (h1 : ∀ p, θ p ≤ 1) (S : Finset P) :
    0 ≤ standMass θ S := by
  unfold standMass
  apply Finset.prod_nonneg
  intro p _
  split_ifs
  · exact h0 p
  · linarith [h1 p]

theorem acceptanceChance_nonneg (rs : Finset R) (rows : R → Finset P) (θ : P → ℚ)
    (h0 : ∀ p, 0 ≤ θ p) (h1 : ∀ p, θ p ≤ 1) : 0 ≤ acceptanceChance rs rows θ :=
  Finset.sum_nonneg fun S _ => standMass_nonneg θ h0 h1 S

theorem acceptanceChance_le_one (rs : Finset R) (rows : R → Finset P) (θ : P → ℚ)
    (h0 : ∀ p, 0 ≤ θ p) (h1 : ∀ p, θ p ≤ 1) : acceptanceChance rs rows θ ≤ 1 := by
  rw [← sum_standMass θ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun S _ _ => standMass_nonneg θ h0 h1 S

/-- A row with no pattern is never served: the acceptance chance is 0. -/
theorem acceptanceChance_empty_row (rs : Finset R) (rows : R → Finset P) (θ : P → ℚ)
    (r : R) (hr : r ∈ rs) (hempty : rows r = ∅) : acceptanceChance rs rows θ = 0 := by
  unfold acceptanceChance
  have : acceptedSets rs rows = ∅ := by
    ext S
    rw [mem_acceptedSets]
    simp only [Finset.notMem_empty, iff_false]
    intro h
    obtain ⟨p, hp, _⟩ := h r hr
    simp [hempty] at hp
  rw [this, Finset.sum_empty]

end Chance

/-! ## The two-outcome prediction and the want term -/

/-- What the want scorer predicts: the cascade is accepted or it is not. -/
inductive Acceptance
  | accepted
  | notAccepted
  deriving DecidableEq, Fintype

noncomputable section

/-- The prediction: accepted with chance `q`. -/
def acceptancePrediction (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : ProbabilityKernel Unit Acceptance :=
  finiteKernel (fun _ o => match o with | .accepted => q | .notAccepted => 1 - q)
    (by intro _ o; cases o <;> simp <;> linarith)
    (by
      intro _
      rw [show (Finset.univ : Finset Acceptance) = {.accepted, .notAccepted} by decide]
      simp)

/-- The terminal preference as a want over the two outcomes: accepted takes the focused weight
11/23, not accepted the stop-the-line weight 1/23
(`futon2.aif.cascade-shape-g/terminal-class-preference`: 55/35/5/5 with the null outcome 15,
over 115, R14 H1). -/
def terminalAcceptanceWant : WantEffect Acceptance where
  c | .accepted => 11 / 23 | .notAccepted => 1 / 23
  nonneg := by intro o; cases o <;> norm_num
  le_one := by intro o; cases o <;> norm_num

/-- The chance the want is met: `1/23 + 10q/23`. -/
theorem acceptance_chance_value (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    chance (acceptancePrediction q h0 h1) terminalAcceptanceWant = 1 / 23 + 10 * q / 23 := by
  unfold chance acceptancePrediction terminalAcceptanceWant
  rw [show (Finset.univ : Finset Acceptance) = {.accepted, .notAccepted} by decide]
  simp [finiteKernel]
  ring

theorem acceptance_wantTerm_value (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    wantTerm (acceptancePrediction q h0 h1) terminalAcceptanceWant = - Real.log (1 / 23 + 10 * q / 23) := by
  unfold wantTerm
  rw [acceptance_chance_value]

/-- A larger acceptance chance gives a strictly smaller want term. -/
theorem acceptance_wantTerm_strictAnti (q q' : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (h0' : 0 ≤ q')
    (h1' : q' ≤ 1) (h : q < q') :
    wantTerm (acceptancePrediction q' h0' h1') terminalAcceptanceWant <
      wantTerm (acceptancePrediction q h0 h1) terminalAcceptanceWant := by
  rw [acceptance_wantTerm_value, acceptance_wantTerm_value]
  have : Real.log (1 / 23 + 10 * q / 23) < Real.log (1 / 23 + 10 * q' / 23) :=
    Real.log_lt_log (by linarith) (by linarith)
  linarith

/-- The want score: the want term minus the novelty credit. The scorer keeps no ambiguity
term. -/
def wantScore (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (novelty : ℝ) : ℝ :=
  wantTerm (acceptancePrediction q h0 h1) terminalAcceptanceWant - novelty

theorem wantScore_value (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (novelty : ℝ) :
    wantScore q h0 h1 novelty = - Real.log (1 / 23 + 10 * q / 23) - novelty := by
  unfold wantScore
  rw [acceptance_wantTerm_value]

/-- Equal acceptance chance and equal novelty give equal scores, whatever the cascades are. -/
theorem wantScore_tie (q q' : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (h0' : 0 ≤ q') (h1' : q' ≤ 1)
    (n n' : ℝ) (hq : q = q') (hn : n = n') : wantScore q h0 h1 n = wantScore q' h0' h1' n' := by
  subst hq; subst hn; rfl

end

/-! ## Worked values at the prior `(1, 1)` -/

open PatternTheta in
/-- At the prior `(1, 1)`, `n` stood and `m` refuted give `(1 + n) / (2 + n + m)`:
the scorer's `counts-of` then `a / (a + b)`. -/
theorem theta_control (xs : List Bool) :
    thetaOf controlReading xs = (1 + successes xs) / (2 + xs.length) := by
  rw [theta_closed_form controlReading xs xs.length (successes xs) rfl rfl]
  norm_num [controlReading]

open PatternTheta in
theorem theta_control_values :
    thetaOf controlReading [] = 1 / 2 ∧
    thetaOf controlReading [true, true] = 3 / 4 ∧
    thetaOf controlReading [false] = 1 / 3 := by
  norm_num [thetaOf, controlReading, successes, failures]

/-- Two rows, each with its own pattern. -/
def twoRowsApart : Fin 2 → Finset (Fin 2) := fun r => {r}

/-- Two rows served by one shared pattern. -/
def twoRowsShared : Fin 2 → Finset (Fin 1) := fun _ => {0}

/-- Two rows; the first has two patterns, the second one. -/
def twoRowsThree : Fin 2 → Finset (Fin 3)
  | 0 => {0, 1}
  | 1 => {2}

/-- Untested patterns (θ = 1/2 each): two rows with a pattern each are accepted with chance
1/4; two rows sharing one pattern, 1/2; a row with two patterns and a row with one, 3/8. -/
theorem acceptance_values_untested :
    acceptanceChance univ twoRowsApart (fun _ => 1 / 2) = 1 / 4 ∧
    acceptanceChance univ twoRowsShared (fun _ => 1 / 2) = 1 / 2 ∧
    acceptanceChance univ twoRowsThree (fun _ => 1 / 2) = 3 / 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> native_decide

/-- With a history: the first pattern stood twice (θ = 3/4), the second is untested. -/
theorem acceptance_value_with_history :
    acceptanceChance univ twoRowsApart (fun p => if p = 0 then 3 / 4 else 1 / 2) = 3 / 8 := by
  native_decide

noncomputable section

/-- The score of two rows with an untested pattern each: chance of the want `7/46`, novelty
`1/4 + 1/4`. -/
theorem wantScore_twoRowsApart_untested :
    wantScore (1 / 4) (by norm_num) (by norm_num)
        (PatternThetaNovelty.readingNovelty PatternTheta.controlReading [] +
          PatternThetaNovelty.readingNovelty PatternTheta.controlReading []) =
      - Real.log (7 / 46) - 1 / 2 := by
  rw [wantScore_value]
  have hn : PatternThetaNovelty.readingNovelty PatternTheta.controlReading [] = 1 / 4 := by
    norm_num [PatternThetaNovelty.readingNovelty, PatternTheta.controlReading,
      PatternTheta.successes, PatternTheta.failures, PatternThetaNovelty.novelty_eq]
  rw [hn]
  norm_num

/-- **A tie.** Two cascades for the same two rows, built from different untested patterns
(`twoRowsApart` read over two disjoint pairs of patterns), have the same acceptance chance and
the same novelty, so the same score: neither is below the other. -/
theorem tie_instance (n : ℝ) :
    ¬ (wantScore (1 / 4) (by norm_num) (by norm_num) n <
        wantScore ((acceptanceChance univ twoRowsApart (fun _ => 1 / 2) : ℚ) : ℝ)
          (by rw [acceptance_values_untested.1]; norm_num)
          (by rw [acceptance_values_untested.1]; norm_num) n) := by
  have h : ((acceptanceChance univ twoRowsApart (fun _ => 1 / 2) : ℚ) : ℝ) = 1 / 4 := by
    rw [acceptance_values_untested.1]; norm_num
  rw [wantScore_value, wantScore_value, h]
  exact lt_irrefl _

end

end DarkTower.WarMachine.WantCascadeAcceptance
