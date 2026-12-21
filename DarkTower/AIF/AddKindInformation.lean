import DarkTower.AIF.AddKind

/-!
# Adding a kind of outcome at a fixed belief

Diagram queue DQ14, criterion 5 (`futon2 wm-defproject.clj`; claude-11,
whistles r14 Q4, r16 Q5, r33). `AddKind` shows that a kind whose likelihood
does not vary with the state changes nothing. This module states what a kind
that does vary with the state adds to one step of `G` for the whole
observation, at a fixed belief `q` over states.

* `Modal.dropNew`: the likelihoods of the other kinds, from a likelihood
  with one more kind.
* `Modal.newInformation`: the mutual information, under the predicted
  observation, between the new kind's outcome and the whole observation of
  the other kinds.
* `Modal.totalCorrelation_addKind`: **the total correlation grows by that
  mutual information.**
* `Modal.newInformation_nonneg`: it is not negative.
* `Modal.wholeG_sum`: one step of `G` for the whole observation is the sum
  over kinds of risk plus ambiguity, plus the total correlation.
* `Modal.wholeG_addKind`: **one step of `G` with the new kind is the step
  without it, plus the new kind's risk and ambiguity, plus the mutual
  information.** Novelty is apart: with counts, the new kind's novelty weight
  is subtracted as well (`KindCounts.noveltyWhole_addKind` in
  `PrecisionLearning`).

So a kind is added without restating the others: their likelihoods, risks
and ambiguities are the same terms as before, and what the new kind brings
is its own risk and ambiguity and one nonnegative term for how much its
outcome and the others' say about each other.

* `KindCounts.newInformation_addFlat`: a new kind whose counts do not vary
  with the state has mutual information 0 with the others.
* `KindCounts.mint`: **minting a kind between trials** is adding a kind with
  flat counts (Joe, 2026-12-13: "kinds themselves could be extensible later
  too"; a run can mint a kind). By `AddKind`'s theorems nothing the trial
  computes changes at that moment except constants in `F` and `G`.

## Declared

* **Minting.** The new kind's outcome levels are fixed when it is minted;
  adding a level to an existing kind is a different operation and is not
  stated. The minted kind's preference counts are a parameter, and are then
  learned like any preference. The observation that led to minting is not
  itself counted: counting starts with the next trial. That a minting is an
  outcome of the War Machine's kind `opening` is said in
  `futon2 holes/labs/wm-contract/outcome-kinds-inventory.md`, not here.
* The belief `q` is fixed. With the new kind observed, later beliefs differ,
  and so do later steps of `G`; that is not stated.
* The preferences must be positive, as for `risk_split`.
-/

set_option linter.unusedSectionVars false

namespace DarkTower.AIF

open scoped BigOperators
open Modalities
open DarkTower.WarMachine.PolicyVariationalFreeEnergy

universe u

variable {M : Type*} {O : M → Type u} {On : Type u}
  {S : Type*} [Fintype S] [DecidableEq S] [Fintype M] [DecidableEq M]
  [∀ m, Fintype (O m)] [Fintype On] [∀ m, DecidableEq (O m)] [DecidableEq On]

/-- A sum over observations with the new kind, as a sum over the new kind's
outcome and the rest. -/
theorem sum_addKind (h : On → (∀ m, O m) → ℝ) :
    ∑ o' : ∀ m', AddKind O On m', h (o' none) (restrict o') = ∑ a, ∑ o, h a o := by
  rw [← Finset.sum_product']
  exact Fintype.sum_equiv (Equiv.piOptionEquivProd (β := AddKind O On)) _
    (fun p : On × (∀ m, O m) => h p.1 p.2) (fun _ => rfl)

namespace Modal

variable (L' : Modal S (AddKind O On))

/-- The likelihoods of the other kinds. -/
def dropNew : Modal S O where
  A := fun m => L'.A (some m)
  A_nonneg := fun m => L'.A_nonneg (some m)
  A_sum := fun m => L'.A_sum (some m)

theorem joint_addKind (s : S) (o' : ∀ m', AddKind O On m') :
    L'.joint s o' = L'.A none s (o' none) * L'.dropNew.joint s (restrict o') := by
  unfold Modal.joint prodMass
  rw [Fintype.prod_option]
  rfl

/-- The predicted observation of the other kinds is the marginal of the
predicted whole observation. -/
theorem sum_predJoint_addKind (q : S → ℝ) (g : (∀ m, O m) → ℝ) :
    ∑ o' : ∀ m', AddKind O On m', L'.predJoint q o' * g (restrict o') =
      ∑ o, L'.dropNew.predJoint q o * g o := by
  have h1 : ∀ o' : ∀ m', AddKind O On m', L'.predJoint q o' * g (restrict o') =
      (fun (a : On) (o : ∀ m, O m) =>
        (∑ s, q s * (L'.A none s a * L'.dropNew.joint s o)) * g o) (o' none) (restrict o') := by
    intro o'
    simp only [Modal.predJoint, L'.joint_addKind]
  rw [Finset.sum_congr rfl fun o' _ => h1 o']
  refine (sum_addKind (fun (a : On) (o : ∀ m, O m) =>
    (∑ s, q s * (L'.A none s a * L'.dropNew.joint s o)) * g o)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  unfold Modal.predJoint
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hA : ∑ a : On, L'.A none s a = 1 := L'.A_sum none s
  rw [← Finset.mul_sum, ← Finset.sum_mul, hA, one_mul]

theorem predJoint_le_dropNew {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (o' : ∀ m', AddKind O On m') :
    L'.predJoint q o' ≤ L'.dropNew.predJoint q (restrict o') := by
  unfold Modal.predJoint
  refine Finset.sum_le_sum fun s _ => ?_
  rw [L'.joint_addKind]
  have hle : L'.A none s (o' none) ≤ 1 := by
    rw [← L'.A_sum none s]
    exact Finset.single_le_sum (f := fun a => L'.A none s a)
      (fun a _ => L'.A_nonneg none s a) (Finset.mem_univ _)
  have hj := L'.dropNew.joint_nonneg s (restrict o')
  nlinarith [hq s, mul_nonneg (hq s) hj, mul_le_of_le_one_left hj hle]

theorem prodMass_predKind_addKind (q : S → ℝ) (o' : ∀ m', AddKind O On m') :
    prodMass (fun m' => L'.predKind q m') o' =
      L'.predKind q none (o' none) *
        prodMass (fun m => L'.dropNew.predKind q m) (restrict o') := by
  unfold prodMass
  rw [Fintype.prod_option]
  rfl

/-- **What the new kind and the others say about each other**: the
divergence of the predicted whole observation from the product of the new
kind's predicted outcome and the predicted observation of the others. -/
noncomputable def newInformation (q : S → ℝ) : ℝ :=
  ∑ o' : ∀ m', AddKind O On m', L'.predJoint q o' *
    Real.log (L'.predJoint q o' /
      (L'.predKind q none (o' none) * L'.dropNew.predJoint q (restrict o')))

/-- **The total correlation grows by the mutual information between the new
kind and the others.** -/
theorem totalCorrelation_addKind {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) :
    L'.totalCorrelation q = L'.dropNew.totalCorrelation q + L'.newInformation q := by
  have hterm : ∀ o' : ∀ m', AddKind O On m',
      L'.predJoint q o' *
        Real.log (L'.predJoint q o' / prodMass (fun m' => L'.predKind q m') o') =
      L'.predJoint q o' *
          Real.log (L'.dropNew.predJoint q (restrict o') /
            prodMass (fun m => L'.dropNew.predKind q m) (restrict o')) +
        L'.predJoint q o' *
          Real.log (L'.predJoint q o' /
            (L'.predKind q none (o' none) * L'.dropNew.predJoint q (restrict o'))) := by
    intro o'
    by_cases h0 : L'.predJoint q o' = 0
    · simp [h0]
    · have hpos : 0 < L'.predJoint q o' :=
        lt_of_le_of_ne (L'.predJoint_nonneg hq o') (Ne.symm h0)
      have hn : L'.predKind q none (o' none) ≠ 0 := (L'.predKind_pos hq hpos none).ne'
      have hdpos : 0 < L'.dropNew.predJoint q (restrict o') :=
        lt_of_lt_of_le hpos (L'.predJoint_le_dropNew hq o')
      have hd : L'.dropNew.predJoint q (restrict o') ≠ 0 := hdpos.ne'
      have hk : prodMass (fun m => L'.dropNew.predKind q m) (restrict o') ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ =>
          (L'.dropNew.predKind_pos hq hdpos m).ne'
      rw [← mul_add]
      congr 1
      rw [L'.prodMass_predKind_addKind, Real.log_div h0 (mul_ne_zero hn hk),
        Real.log_mul hn hk, Real.log_div hd hk, Real.log_div h0 (mul_ne_zero hn hd),
        Real.log_mul hn hd]
      ring
  unfold Modal.totalCorrelation newInformation
  rw [Finset.sum_congr rfl fun o' _ => hterm o', Finset.sum_add_distrib]
  congr 1
  exact L'.sum_predJoint_addKind q fun o =>
    Real.log (L'.dropNew.predJoint q o / prodMass (fun m => L'.dropNew.predKind q m) o)

/-- The mutual information is not negative (Gibbs' inequality). -/
theorem newInformation_nonneg {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (h1 : ∑ s, q s = 1) :
    0 ≤ L'.newInformation q := by
  classical
  have hsum : ∑ o' : ∀ m', AddKind O On m',
      L'.predKind q none (o' none) * L'.dropNew.predJoint q (restrict o') = 1 := by
    have hP : ∑ a : On, L'.predKind q none a = 1 := L'.predKind_sum h1 none
    rw [sum_addKind (fun (a : On) (o : ∀ m, O m) =>
      L'.predKind q none a * L'.dropNew.predJoint q o), ← Finset.sum_mul_sum,
      hP, L'.dropNew.predJoint_sum h1, one_mul]
  have hk := klSum_nonneg (L'.predJoint q)
    (fun o' => L'.predKind q none (o' none) * L'.dropNew.predJoint q (restrict o'))
    (L'.predJoint_nonneg hq) (L'.predJoint_sum h1)
    (fun o' => mul_nonneg (L'.predKind_nonneg hq none _) (L'.dropNew.predJoint_nonneg hq _))
    hsum
    (fun o' ho => mul_pos (L'.predKind_pos hq ho none)
      (lt_of_lt_of_le ho (L'.predJoint_le_dropNew hq o')))
  have e : klSum (L'.predJoint q)
      (fun o' => L'.predKind q none (o' none) * L'.dropNew.predJoint q (restrict o')) =
      L'.newInformation q := by
    unfold klSum qsupport newInformation
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun o' _ => ?_
    split_ifs with hpos
    · rfl
    · have : L'.predJoint q o' = 0 :=
        le_antisymm (not_lt.mp hpos) (L'.predJoint_nonneg hq o')
      simp [this]
  rw [← e]; exact hk

end Modal

namespace Modal

variable {M₀ : Type*} [Fintype M₀] [DecidableEq M₀] {O₀ : M₀ → Type*} [∀ m, Fintype (O₀ m)]
  [∀ m, DecidableEq (O₀ m)] (L : Modal S O₀)

/-- One step of `G` for the whole observation: the sum over kinds of risk
plus ambiguity, plus the total correlation. -/
theorem wholeG_sum {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (C : ∀ m, O₀ m → ℝ)
    (hC : ∀ m a, 0 < C m a) :
    L.wholeG q C = ∑ m, (L.kindRisk q C m + L.kindAmbiguity q m) + L.totalCorrelation q := by
  unfold wholeG
  rw [L.risk_split hq C hC, Finset.sum_add_distrib]
  have : ∑ s, q s * -(∑ o, L.joint s o * Real.log (L.joint s o)) =
      ∑ m, L.kindAmbiguity q m := by
    unfold kindAmbiguity
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, L.joint_entropy s]
  rw [this]; ring

end Modal

namespace Modal

variable (L' : Modal S (AddKind O On))

/-- **One step of `G` with one more kind**: the step without it, plus the new
kind's risk and ambiguity, plus the mutual information between the new kind
and the others. -/
theorem wholeG_addKind {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (C' : ∀ m', AddKind O On m' → ℝ)
    (hC' : ∀ m' a, 0 < C' m' a) :
    L'.wholeG q C' =
      L'.dropNew.wholeG q (fun m => C' (some m)) +
        (L'.kindRisk q C' none + L'.kindAmbiguity q none) + L'.newInformation q := by
  rw [L'.wholeG_sum hq C' hC', L'.dropNew.wholeG_sum hq (fun m => C' (some m))
    (fun m a => hC' (some m) a), L'.totalCorrelation_addKind hq, Fintype.sum_option]
  have : ∀ m, L'.kindRisk q C' (some m) + L'.kindAmbiguity q (some m) =
      L'.dropNew.kindRisk q (fun m => C' (some m)) m + L'.dropNew.kindAmbiguity q m :=
    fun m => rfl
  rw [Finset.sum_congr rfl fun m _ => this m]
  ring

end Modal

/-! ## A kind that says nothing about the state, and minting a kind -/

namespace KindCounts

variable (k : KindCounts S O) (an cn : On → ℝ) (han : ∀ o, 0 < an o) (hcn : ∀ o, 0 < cn o)
  [∀ m, Nonempty (O m)] [Nonempty On]

/-- Without the new kind, the likelihood of the larger counts is that of the
smaller. -/
theorem addFlat_dropNew : (k.addFlat an cn han hcn).likelihood.dropNew = k.likelihood := rfl

/-- **A new kind whose counts do not vary with the state has mutual
information 0 with the others.** This is `addFlat_totalCorrelation` read
through the chain rule, and checks the chain rule against `AddKind`. -/
theorem newInformation_addFlat {q : S → ℝ} (hq : ∀ s, 0 ≤ q s) (hq1 : ∑ s, q s = 1) :
    (k.addFlat an cn han hcn).likelihood.newInformation q = 0 := by
  have h1 := (k.addFlat an cn han hcn).likelihood.totalCorrelation_addKind hq
  rw [k.addFlat_totalCorrelation an cn han hcn hq1, k.addFlat_dropNew an cn han hcn] at h1
  linarith

/-- **Minting a kind between trials**: the counts with one more kind, whose
likelihood counts are the same in every state. It is `addFlat`; the name
records the use. At the moment of minting no belief, posterior over policies
or action changes (`beliefUnder_addFlat`, `policyPosterior_addFlat`,
`yields_addFlat`), `G` changes by a constant (`expectedFreeEnergy_addFlat`),
and the other kinds learn as before (`learnTrial_addFlat_a`). What changes
later is what the new kind's counts learn. -/
def mint : KindCounts S (AddKind O On) := k.addFlat an cn han hcn

theorem mint_eq : k.mint an cn han hcn = k.addFlat an cn han hcn := rfl

end KindCounts

end DarkTower.AIF
