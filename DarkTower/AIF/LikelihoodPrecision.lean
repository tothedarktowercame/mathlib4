import DarkTower.AIF.ModalLearning

/-!
# A precision on the likelihood

Diagram queue DQ2 (`futon2 wm-defproject.clj`): how much several kinds of
outcome weigh. Joe, 2026-12-13: "I think B.13 to B.15 is the right answer".
Each kind counts in full: `G` is for the whole observation (`Modalities`,
`AddKind`), and there is no division by the number of kinds. A kind is made
to count less, or more, by a **precision on its likelihood**, Parr, Pezzulo
and Friston 2022, appendix B.2.4 (eqs B.13 to B.20; read from the PDF, pp.
248–249, on 2026-12-13).

* `Modal.partition`: `Z(ζ)_j = Σ_i (A_ij)^ζ` (B.18).
* `Modal.temper`: the likelihood with precision, `σ(ζ ln A)`: each entry
  raised to the precision and renormalised over outcomes. It is again a
  `Modal`, so what is stated for any `Modal` (the split of risk and
  ambiguity, the step of `G` for the whole observation) holds of it as it
  stands. Conservativity in `AddKind` is stated for a kind whose counts do
  not vary with the state, and a muted kind is not an instance of that.
* `temper_one`: at precision one it is the likelihood itself.
* `temper_zero`, `temper_zero_const`: at precision zero every outcome of the
  kind is equally likely in every state, so the kind says nothing about the
  state. Such a kind changes no belief, and `F` only by a constant: that
  follows from `ScaledLikelihood.ReadsThrough`, but the instance for a muted
  kind in `trialζ` is not stated here (DQ15). **Whether it changes the
  choice depends on its novelty**: in `KindCounts.trialζ` novelty stays on
  the counts, which do vary with the state, so a muted kind can still draw
  exploration. The choice is unchanged where that kind's novelty does not
  vary with the belief; otherwise it can change. Joe, 2026-12-13: "giving it a chance of being explored seems fair.
  If we really want it gone we can delete it." So a muted kind keeps its
  novelty, and a kind is removed by taking it out of the model.
* `precisionRate`, `PrecisionSettled`: the update of the rate and the
  precision as one over the rate (B.15). `precisionRatePrinted`: B.19 as
  printed.
* `KindCounts.trialζ`: the trial from per-kind counts with a precision on
  its likelihood; `trialζ_one`: at precision one it is `KindCounts.trial`.

## Declared

* **The index of the precision.** The book has one kind of outcome and "a
  (row) vector of precisions for A, where each state (column of A) is
  associated with its own precision parameter" (p. 249). Here the precision
  is `ζ m s`, one for each kind and state. A precision per kind is the case
  where it does not depend on `s`; the book's is the case of one kind. Which
  the War Machine uses is open.
* **The update is specified as the derivative, not as printed.** B.19 is
  announced as `∂_ζ F = 0`. Differentiating the book's `F_π` (B.17) by the
  precision of state `j` gives, at each step, the belief in `j` times
  `Σ_i (Ã_ij − o_τ(i))·ln A_ij`, with `Ã` the precise likelihood: that is
  `precisionRate`. The printed B.19,
  `β_ζ = Σ_τ (o^ζ_τ − o_τ)·ln A + β_ζ(prior)` with `o^ζ_τ = σ(ζ ln A)·s_τ`,
  read as a row vector over states, is `precisionRatePrinted`. The two agree
  at the entry of a state that is certain (`precisionRate_eq_printed_of_certain`).
  At every other entry the derivative adds nothing and the printed form adds
  `Σ_i (Ã_ij − o_τ(i))·ln A_ik`: it moves the precision of a state the agent
  is sure it is not in. The precedent is novelty in `Turn` (eq. 42 against
  eq. 58). Found by claude-11 (whistle r18). Joe, 2026-12-13: "I'm happy to
  follow the 'repaired literature' (we can include a comment or footnote
  mentioning that we have corrected an inconsistency)". **This is such a
  correction**: the specification's update is the stationary point the book
  announces, not the vector it prints.
* **The belief that enters the update** (`X τ`) is the belief about step `τ`
  averaged over policies: B.17 has `s_πτ` inside an expectation over `π`.
  It is a parameter here.
* **Zero entries.** `ln A` is taken with `Real.log`, which is 0 at 0; for a
  likelihood with a zero entry the book's `ln A` is `−∞` and the update is
  not meaningful. At precision zero a zero entry becomes `0^0 = 1`, so that
  outcome becomes as likely as the others; the book's `0·(−∞)` is undefined
  there. A likelihood read from positive counts has no zero entry.
* **A settled precision need not exist.** At precision one with a hard
  outcome, a step's term is the mean of `ln A` less `ln A` of what was
  observed, which is negative whenever the outcome was more likely than
  average. A run of well-predicted outcomes with a small prior rate drives
  the rate to zero or below. The rate needs a floor, or the gradient form
  (B.20) with a stopping rule; neither is stated.
* **Novelty and learning with a precision** are left open by the
  literature, as far as claude-11 and I know. In `trialζ` they stay on the
  counts, by Joe's word above.
* **Not the reference code's `zeta`.** `spm_MDP_VB_X.m` has no likelihood
  precision. Its `MDP.zeta` is the window for pruning policies and its
  `MDP.lambda` the precision for sampling the action (read by claude-11).
* The gamma prior (B.14) enters only through its rate. The free energy with
  its precision terms (B.16, B.17) is not stated, as it is not in `Turn`.
  The precision for transitions (`ω`) is not stated.
* Dividing `G` by the number of kinds corresponds to multiplying the
  starting temperature by it (argument checked by claude-11, whistle r12;
  not proved in Lean). `KindCounts.kindAverageG_addFlat` shows the scaling
  in one case. The average is not adopted.
-/

namespace DarkTower.AIF

open scoped BigOperators

variable {S : Type*} {M : Type*} {O : M → Type*} [∀ m, Fintype (O m)]

namespace Modal

variable (L : Modal S O) (ζ : M → S → ℝ)

/-- The partition function `Z(ζ)_j = Σ_i (A_ij)^ζ` (B.18). -/
noncomputable def partition (m : M) (s : S) : ℝ := ∑ a, L.A m s a ^ ζ m s

theorem partition_pos (m : M) (s : S) : 0 < L.partition ζ m s := by
  have hex : ∃ a, 0 < L.A m s a := by
    by_contra hno
    have h0 : ∑ a, L.A m s a ≤ 0 :=
      Finset.sum_nonpos fun a _ => not_lt.mp (not_exists.mp hno a)
    rw [L.A_sum m s] at h0
    exact absurd h0 (by norm_num)
  obtain ⟨a, ha⟩ := hex
  exact Finset.sum_pos' (fun b _ => Real.rpow_nonneg (L.A_nonneg m s b) _)
    ⟨a, Finset.mem_univ a, Real.rpow_pos_of_pos ha _⟩

/-- **The likelihood with precision `ζ`**: `σ(ζ ln A)`, each entry raised to
the precision and renormalised over the outcomes of its kind (B.17, B.18). -/
noncomputable def temper : Modal S O where
  A := fun m s a => L.A m s a ^ ζ m s / L.partition ζ m s
  A_nonneg := fun m s a =>
    div_nonneg (Real.rpow_nonneg (L.A_nonneg m s a) _) (L.partition_pos ζ m s).le
  A_sum := fun m s => by
    rw [← Finset.sum_div]
    exact div_self (L.partition_pos ζ m s).ne'

/-- At precision one the likelihood is unchanged. -/
theorem temper_one (m : M) (s : S) (a : O m) (h : ζ m s = 1) :
    (L.temper ζ).A m s a = L.A m s a := by
  show L.A m s a ^ ζ m s / L.partition ζ m s = _
  unfold partition
  simp only [h, Real.rpow_one, L.A_sum m s, div_one]

/-- At precision zero every outcome of the kind is equally likely. -/
theorem temper_zero (m : M) (s : S) (a : O m) (h : ζ m s = 0) :
    (L.temper ζ).A m s a = 1 / Fintype.card (O m) := by
  show L.A m s a ^ ζ m s / L.partition ζ m s = _
  unfold partition
  simp [h]

/-- **A kind at precision zero says nothing about the state**: its
likelihood is the same in every state. -/
theorem temper_zero_const (m : M) (h : ∀ s, ζ m s = 0) (s s' : S) (a : O m) :
    (L.temper ζ).A m s a = (L.temper ζ).A m s' a := by
  rw [L.temper_zero ζ m s a (h s), L.temper_zero ζ m s' a (h s')]

variable [Fintype S]

/-- The outcome of kind `m` expected under the precise likelihood and a
belief `X` over states: `o^ζ = σ(ζ ln A)·s` (B.18). -/
noncomputable def temperedOutcome (X : S → ℝ) (m : M) (a : O m) : ℝ :=
  (L.temper ζ).predKind X m a

/-- **The rate of the precision after a trial**: the prior rate plus, over
the steps `0 … T`, the belief in state `s` times (the outcomes expected in
that state under the precise likelihood, less those observed), against
`ln A` in that state. This is the derivative of the book's `F_π` (B.17),
worked by hand (claude-11, whistle r18); B.16 and B.17 are not stated in
Lean, so it is not proved here.
**Correction of the literature**: the book's printed update (B.19,
`precisionRatePrinted`) is not this derivative; see the header.
`ℓ τ m` is kind `m`'s outcome vector at step `τ` and `X τ` the belief about
the state at `τ`, averaged over policies. -/
noncomputable def precisionRate (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ)
    (X : ℕ → S → ℝ) (m : M) (s : S) : ℝ :=
  rate₀ m s + ∑ τ ∈ Finset.range (T + 1), X τ s * ∑ a,
    ((L.temper ζ).A m s a - ℓ τ m a) * Real.log (L.A m s a)

/-- B.19 as printed, read as a row vector over states: the outcomes expected
under the precise likelihood and the whole belief, less those observed,
against `ln A` in state `s`. Stated for comparison; not the specification. -/
noncomputable def precisionRatePrinted (rate₀ : M → S → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (X : ℕ → S → ℝ) (m : M) (s : S) : ℝ :=
  rate₀ m s + ∑ τ ∈ Finset.range (T + 1), ∑ a,
    (L.temperedOutcome ζ (X τ) m a - ℓ τ m a) * Real.log (L.A m s a)

/-- **Where the state is certain, the two agree at that state's entry.** At
the other states the specified rate does not move from its prior value. -/
theorem precisionRate_eq_printed_of_certain [DecidableEq S] (rate₀ : M → S → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (j : S) (m : M) :
    L.precisionRate ζ rate₀ T ℓ (fun _ s => if s = j then 1 else 0) m j =
      L.precisionRatePrinted ζ rate₀ T ℓ (fun _ s => if s = j then 1 else 0) m j := by
  unfold precisionRate precisionRatePrinted temperedOutcome predKind
  simp

omit [Fintype S] in
/-- Where the state is certain, the specified rate of any other state stays
at its prior value. -/
theorem precisionRate_of_certain_ne [DecidableEq S] (rate₀ : M → S → ℝ) (T : ℕ)
    (ℓ : ℕ → ∀ m, O m → ℝ) (j k : S) (hk : k ≠ j) (m : M) :
    L.precisionRate ζ rate₀ T ℓ (fun _ s => if s = j then 1 else 0) m k = rate₀ m k := by
  unfold precisionRate
  simp [hk]

/-- **The precision is settled**: its rate is positive and the precision is
one over the rate (B.15), where the rate is computed at that precision.
Existence is not shown, and can fail (see the header). -/
def PrecisionSettled (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ)
    (X : ℕ → S → ℝ) : Prop :=
  ∀ m s, 0 < L.precisionRate ζ rate₀ T ℓ X m s ∧
    ζ m s = 1 / L.precisionRate ζ rate₀ T ℓ X m s

omit [Fintype S] in
/-- Two likelihoods with the same tables are the same. -/
theorem ext_A {L L' : Modal S O} (h : L.A = L'.A) : L = L' := by
  cases L; cases L'
  simp only at h
  subst h
  rfl

omit [Fintype S] in
/-- At precision one everywhere, the precise likelihood is the likelihood. -/
theorem temper_eq_self (h : ∀ m s, ζ m s = 1) : L.temper ζ = L :=
  ext_A (funext fun m => funext fun s => funext fun a => L.temper_one ζ m s a (h m s))

end Modal

/-! ## The trial from per-kind counts, with a precision -/

namespace KindCounts

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision
open Modalities

variable [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M] [∀ m, DecidableEq (O m)]
  [∀ m, Nonempty (O m)] {U : Type*} {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] {T : ℕ}
  (k : KindCounts S O) (ζ : M → S → ℝ) (F : ForwardModel S O₀ U)
  (E : Habit (Policy U T)) (β : PolicyTemperature) (hT : 0 < T)

/-- **The trial from per-kind counts with a precision on the likelihood.**
The likelihood is the one read from the counts, made precise by `ζ`. The
preference, and the novelty weight, are read from the counts as in
`KindCounts.trial`: novelty and learning are not made precise (a choice; see
the header). -/
noncomputable def trialζ : Trial S (∀ m, O m) U T where
  gen := ⟨(k.likelihood.temper ζ).whole F,
    Preference.constant (prodMass k.preference)
      (fun o => prodMass_nonneg (fun m a => (k.preference_pos m a).le) o), E⟩
  betaPrior := β
  horizon_pos := hT
  novelty := k.noveltyWhole
  novelty_nonneg := k.noveltyWhole_nonneg

/-- At precision one everywhere it is the trial without a precision. -/
theorem trialζ_one (h : ∀ m s, ζ m s = 1) : k.trialζ ζ F E β hT = k.trial F E β hT := by
  unfold trialζ KindCounts.trial
  rw [k.likelihood.temper_eq_self ζ h]

end KindCounts

end DarkTower.AIF
