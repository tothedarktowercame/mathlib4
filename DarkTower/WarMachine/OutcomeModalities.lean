import DarkTower.WarMachine.CascadeEFE

/-!
# Outcome modalities: product outcomes and product preferences

Parr, Pezzulo and Friston index outcomes and prior preferences by modality:
"both superscripts and curly brackets pertain to the outcome modalities"
(`refs/parr2022.txt:13534-13560`, appendix C.5, with `C{1}` and `C{2}`).  Expected
free energy's risk is a divergence over the predicted outcomes (Da Costa et al.
2020, equation 42, `refs/dacosta2020.txt:1403`).

With `CascadeCoApplyG` generic in its outcome type, a policy that is observed in
two modalities has outcome type `A × B` and preference `prodKernel cA cB`.  This
module states what that gives:

* `risk_prod`: when the predicted outcome factorises, `q = prodKernel qA qB`, risk
  over the product is the sum of the per-modality risks.
* `correlated_risk_ne_sum`: when the prediction does not factorise, the sum of
  per-modality risks is not the risk.  The two modalities are then not separable
  and the joint divergence must be used.

Risk is written as `∑ o, klTerm (q o) (c o)`, which is `CascadeEFE.risk` with its
admissibility argument erased (`riskSum_eq_risk`).
-/

namespace DarkTower.WarMachine.OutcomeModalities

open scoped BigOperators
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE

noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The product of two outcome distributions (or of two preferences). -/
def prodKernel (p : ProbabilityKernel Unit A) (q : ProbabilityKernel Unit B) :
    ProbabilityKernel Unit (A × B) :=
  finiteKernel (fun _ ab => p.mass () ab.1 * q.mass () ab.2)
    (by intro _ ab; exact mul_nonneg (p.nonnegative () _) (q.nonnegative () _))
    (by
      intro _
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, kernel_sum q (), mul_one]
      exact kernel_sum p ())

@[simp] theorem prodKernel_mass (p : ProbabilityKernel Unit A) (q : ProbabilityKernel Unit B)
    (ab : A × B) : (prodKernel p q).mass () ab = p.mass () ab.1 * q.mass () ab.2 := rfl

/-- Risk as a plain sum: `CascadeEFE.risk` without its admissibility argument. -/
def riskSum {O : Type*} [Fintype O] (q c : ProbabilityKernel Unit O) : ℝ :=
  ∑ o, klTerm (q.mass () o) (c.mass () o)

theorem riskSum_eq_risk {O : Type*} [Fintype O] (q c : ProbabilityKernel Unit O)
    (h : PreferenceRiskSeparation.riskAdmissible q c) : risk q c h = riskSum q c := rfl

/-- The KL summand of a product splits, under the admissibility side conditions. -/
theorem klTerm_mul {x y c d : ℝ}
    (hc : x ≠ 0 → 0 < c) (hd : y ≠ 0 → 0 < d) :
    klTerm (x * y) (c * d) = y * klTerm x c + x * klTerm y d := by
  by_cases hx0 : x = 0
  · simp [klTerm, hx0]
  by_cases hy0 : y = 0
  · simp [klTerm, hy0]
  have hc0 := hc hx0
  have hd0 := hd hy0
  have hxy : x * y ≠ 0 := mul_ne_zero hx0 hy0
  have h1 : x / c ≠ 0 := div_ne_zero hx0 hc0.ne'
  have h2 : y / d ≠ 0 := div_ne_zero hy0 hd0.ne'
  simp only [klTerm, hxy, hx0, hy0, if_false]
  rw [show x * y / (c * d) = (x / c) * (y / d) by
        field_simp]
  rw [Real.log_mul h1 h2]
  ring

/-- Admissibility of a preference for a prediction, pointwise. -/
def admissible {O : Type*} (q c : ProbabilityKernel Unit O) : Prop :=
  ∀ o, q.mass () o ≠ 0 → 0 < c.mass () o

/-- **Factorised prediction:** risk over two modalities is the sum of the
per-modality risks. -/
theorem risk_prod (qA cA : ProbabilityKernel Unit A) (qB cB : ProbabilityKernel Unit B)
    (hA : admissible qA cA) (hB : admissible qB cB) :
    riskSum (prodKernel qA qB) (prodKernel cA cB) = riskSum qA cA + riskSum qB cB := by
  unfold riskSum
  rw [Fintype.sum_prod_type]
  simp only [prodKernel_mass]
  have hsplit : ∀ a b, klTerm (qA.mass () a * qB.mass () b) (cA.mass () a * cB.mass () b) =
      qB.mass () b * klTerm (qA.mass () a) (cA.mass () a) +
        qA.mass () a * klTerm (qB.mass () b) (cB.mass () b) := fun a b =>
    klTerm_mul (hA a) (hB b)
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    kernel_sum qB (), one_mul]
  congr 1
  rw [← Finset.sum_mul, kernel_sum qA (), one_mul]

/-! ## Control: a correlated prediction is not the sum of its marginals

Two Boolean modalities, preference uniform on each.  The prediction puts mass
one half on `(true, true)` and on `(false, false)`.  Each marginal is uniform, so
each per-modality risk is zero; the joint risk is `log 2`.  Summing marginal risks
would report this policy as preference-neutral when it is not. -/

def uniformBool : ProbabilityKernel Unit Bool :=
  finiteKernel (fun _ _ => 1 / 2) (by intros; norm_num) (by intro; simp)

def correlated : ProbabilityKernel Unit (Bool × Bool) :=
  finiteKernel (fun _ ab => if ab.1 = ab.2 then 1 / 2 else 0)
    (by intro _ ab; by_cases h : ab.1 = ab.2 <;> simp [h])
    (by intro; simp [Fintype.sum_prod_type])

def fstMarginal (q : ProbabilityKernel Unit (A × B)) : ProbabilityKernel Unit A :=
  finiteKernel (fun _ a => ∑ b, q.mass () (a, b))
    (by intro _ a; exact Finset.sum_nonneg fun b _ => q.nonnegative () _)
    (by intro _; rw [← Fintype.sum_prod_type']; exact kernel_sum q ())

def sndMarginal (q : ProbabilityKernel Unit (A × B)) : ProbabilityKernel Unit B :=
  finiteKernel (fun _ b => ∑ a, q.mass () (a, b))
    (by intro _ b; exact Finset.sum_nonneg fun a _ => q.nonnegative () _)
    (by intro _; rw [Finset.sum_comm, ← Fintype.sum_prod_type']; exact kernel_sum q ())

theorem correlated_joint_risk :
    riskSum correlated (prodKernel uniformBool uniformBool) = Real.log 2 := by
  simp [riskSum, correlated, uniformBool, prodKernel, finiteKernel, klTerm,
    Fintype.sum_prod_type]

theorem correlated_marginal_risks :
    riskSum (fstMarginal correlated) uniformBool = 0 ∧
      riskSum (sndMarginal correlated) uniformBool = 0 := by
  constructor <;>
  simp [riskSum, fstMarginal, sndMarginal, correlated, uniformBool, finiteKernel, klTerm]

theorem correlated_risk_ne_sum :
    riskSum correlated (prodKernel uniformBool uniformBool) ≠
      riskSum (fstMarginal correlated) uniformBool +
        riskSum (sndMarginal correlated) uniformBool := by
  rw [correlated_joint_risk, correlated_marginal_risks.1, correlated_marginal_risks.2]
  simpa using (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

/-! ## General case: the chain rule for risk over two modalities

For any joint prediction `q` with marginals `qA`, `qB`,

  risk(q ‖ cA ⊗ cB) = risk(qA ‖ cA) + risk(qB ‖ cB) + risk(q ‖ qA ⊗ qB).

The last term is the mutual information between the modalities under `q`; it is
zero exactly when `q` factorises, which recovers `risk_prod`. -/

theorem klTerm_eq_mul_log (x c : ℝ) : klTerm x c = x * Real.log (x / c) := by
  by_cases hx : x = 0 <;> simp [klTerm, hx]

theorem fstMarginal_pos (q : ProbabilityKernel Unit (A × B)) (a : A) (b : B)
    (h : q.mass () (a, b) ≠ 0) : 0 < (fstMarginal q).mass () a := by
  have hle : q.mass () (a, b) ≤ ∑ b', q.mass () (a, b') :=
    Finset.single_le_sum (f := fun b' => q.mass () (a, b')) (fun b' _ => q.nonnegative () _)
      (Finset.mem_univ b)
  exact lt_of_lt_of_le (lt_of_le_of_ne (q.nonnegative () _) (Ne.symm h)) hle

theorem sndMarginal_pos (q : ProbabilityKernel Unit (A × B)) (a : A) (b : B)
    (h : q.mass () (a, b) ≠ 0) : 0 < (sndMarginal q).mass () b := by
  have hle : q.mass () (a, b) ≤ ∑ a', q.mass () (a', b) :=
    Finset.single_le_sum (f := fun a' => q.mass () (a', b)) (fun a' _ => q.nonnegative () _)
      (Finset.mem_univ a)
  exact lt_of_lt_of_le (lt_of_le_of_ne (q.nonnegative () _) (Ne.symm h)) hle

theorem risk_chain (q : ProbabilityKernel Unit (A × B))
    (cA : ProbabilityKernel Unit A) (cB : ProbabilityKernel Unit B)
    (hA : admissible (fstMarginal q) cA) (hB : admissible (sndMarginal q) cB) :
    riskSum q (prodKernel cA cB) =
      riskSum (fstMarginal q) cA + riskSum (sndMarginal q) cB +
        riskSum q (prodKernel (fstMarginal q) (sndMarginal q)) := by
  set qA := fstMarginal q
  set qB := sndMarginal q
  have hpoint : ∀ a b, klTerm (q.mass () (a, b)) (cA.mass () a * cB.mass () b) =
      q.mass () (a, b) * Real.log (qA.mass () a / cA.mass () a) +
        q.mass () (a, b) * Real.log (qB.mass () b / cB.mass () b) +
        klTerm (q.mass () (a, b)) (qA.mass () a * qB.mass () b) := by
    intro a b
    by_cases h : q.mass () (a, b) = 0
    · simp [klTerm, h]
    have pA := fstMarginal_pos q a b h
    have pB := sndMarginal_pos q a b h
    have cApos := hA a pA.ne'
    have cBpos := hB b pB.ne'
    have hq : 0 < q.mass () (a, b) := lt_of_le_of_ne (q.nonnegative () _) (Ne.symm h)
    have pA' : 0 < qA.mass () a := pA
    have pB' : 0 < qB.mass () b := pB
    simp only [klTerm, h, if_false]
    rw [show q.mass () (a, b) / (cA.mass () a * cB.mass () b) =
          (qA.mass () a / cA.mass () a) * (qB.mass () b / cB.mass () b) *
            (q.mass () (a, b) / (qA.mass () a * qB.mass () b)) by
          field_simp]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  have hfst : ∑ a, ∑ b, q.mass () (a, b) * Real.log (qA.mass () a / cA.mass () a) =
      riskSum qA cA := by
    unfold riskSum
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_mul, klTerm_eq_mul_log]
    rfl
  have hsnd : ∑ a, ∑ b, q.mass () (a, b) * Real.log (qB.mass () b / cB.mass () b) =
      riskSum qB cB := by
    unfold riskSum
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul, klTerm_eq_mul_log]
    rfl
  unfold riskSum
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [prodKernel_mass]
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [hfst, hsnd]
  rfl

end
end DarkTower.WarMachine.OutcomeModalities
