import DarkTower.AIF.Modalities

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
  `Modal`, so everything stated for several kinds (the split of risk and
  ambiguity, the trial's `G`, conservativity) holds of it as it stands.
* `temper_one`: at precision one it is the likelihood itself.
* `temper_zero`, `temper_zero_const`: at precision zero every outcome of the
  kind is equally likely in every state, so the kind says nothing about the
  state. By `AddKind`, such a kind changes no belief and no choice.
* `precisionRate`, `PrecisionSettled`: the update of the rate (B.19) and the
  precision as one over the rate (B.15).

## Declared

* **The index of the precision.** The book has one kind of outcome and "a
  (row) vector of precisions for A, where each state (column of A) is
  associated with its own precision parameter" (p. 249). Here the precision
  is `ζ m s`, one for each kind and state. A precision per kind is the case
  where it does not depend on `s`; the book's is the case of one kind. Which
  the War Machine uses is open.
* **The update is stated as printed** (B.19):
  `β_ζ = Σ_τ (o^ζ_τ − o_τ)·ln A + β_ζ(prior)`, with
  `o^ζ_τ = σ(ζ ln A)·s_τ` the outcome expected under the precise likelihood
  and `o_τ` the outcome observed. Read as a row vector over states, its
  entry for state `j` is `Σ_i (o^ζ_τ(i) − o_τ(i))·ln A_ij`. Differentiating
  the book's own `F_π` (B.17) by `ζ_j` gives each step's term weighted by the
  belief in state `j`, with the expectation taken in that state alone. The
  two agree when the state is certain. The printed form is stated; the other
  is not.
* `ln A` is taken with `Real.log`, which is 0 at 0. For a likelihood with a
  zero entry the book's `ln A` is `−∞` and the update is not meaningful; a
  likelihood read from positive counts has no zero entry.
* The gamma prior (B.14) enters only through its rate. The free energy with
  its precision terms (B.16, B.17) is not stated, as it is not in `Turn`.
* Nothing here shows that a settled precision exists, or that the rate is
  positive. The precision for transitions (`ω`) is not stated.
* Nothing here puts the precise likelihood into `Turn` or into learning: a
  trial is given a likelihood, and this module says how one with a precision
  is made.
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

/-- **The rate of the precision after a trial** (B.19, as printed): the
prior rate plus, over the steps `0 … T`, the outcomes expected under the
precise likelihood less those observed, against `ln A`. `ℓ τ m` is kind
`m`'s outcome vector at step `τ` and `X τ` the belief about the state at
`τ`. -/
noncomputable def precisionRate (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ)
    (X : ℕ → S → ℝ) (m : M) (s : S) : ℝ :=
  rate₀ m s + ∑ τ ∈ Finset.range (T + 1), ∑ a,
    (L.temperedOutcome ζ (X τ) m a - ℓ τ m a) * Real.log (L.A m s a)

/-- **The precision is settled**: its rate is positive and the precision is
one over the rate (B.15), where the rate is computed at that precision
(B.19). Existence is not shown. -/
def PrecisionSettled (rate₀ : M → S → ℝ) (T : ℕ) (ℓ : ℕ → ∀ m, O m → ℝ)
    (X : ℕ → S → ℝ) : Prop :=
  ∀ m s, 0 < L.precisionRate ζ rate₀ T ℓ X m s ∧
    ζ m s = 1 / L.precisionRate ζ rate₀ T ℓ X m s

end Modal

end DarkTower.AIF
