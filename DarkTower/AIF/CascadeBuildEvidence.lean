import DarkTower.AIF.CascadeBuild

/-!
# Evidence for adding a pattern to a cascade

Supervised structure learning compares an augmented model with its parent by
posterior log odds: a log marginal-likelihood difference for the new
observation plus a model prior expressed through expected free energy
(`futon2/holes/labs/wm-contract/refs/friston2023ssl.txt:444-448`; see also
the model comparison at lines 59-62 and growth at lines 78-81). The
EFE-derived prior has the same negative-`G` exponential form as policy
selection in `DarkTower/AIF/PolicySelection.lean:23-29`.

The War Machine instantiates the structural vocabulary with fitted patterns
and joinings, and obtains fit verdicts from an external judge rather than
computing evidence directly. This module states the binary comparison for a
pattern just added. The existing model has no corresponding hidden fit fact
or component reader for a joining, so no joining analogue is invented here.
-/

namespace DarkTower.AIF.CascadeBuild

variable {ι J E X : Type} [Fintype E]

/-- Logistic conversion from log odds to probability. -/
noncomputable def logistic (z : ℝ) : ℝ := Real.exp z / (1 + Real.exp z)

/-- Evidence difference between the hypotheses that pattern `i` fits and
does not fit, after verdict `v`. -/
noncomputable def fitEvidenceDiff (R : Readers ι J E X) (i : ι) (v : Verdict) : ℝ :=
  Real.log (R.reader i true v) - Real.log (R.reader i false v)

/-- Log prior odds that a pattern fits. -/
noncomputable def fitPriorLogOdds (π₀ : ℝ) : ℝ := Real.log (π₀ / (1 - π₀))

/-- The EFE-derived log-prior advantage of the augmented structure. -/
def priorDiff (gParent gAugmented : ℝ) : ℝ := gParent - gAugmented

/-- Posterior probability from one binary fit verdict. -/
noncomputable def fitPosterior (R : Readers ι J E X) (i : ι) (v : Verdict)
    (π₀ : ℝ) : ℝ :=
  R.reader i true v * π₀ /
    (R.reader i true v * π₀ + R.reader i false v * (1 - π₀))

/-- Total log odds for adding a pattern: hidden-fit prior, verdict evidence,
and the EFE-derived structural prior. -/
noncomputable def additionLogOdds (R : Readers ι J E X) (i : ι) (v : Verdict)
    (gParent gAugmented π₀ : ℝ) : ℝ :=
  fitPriorLogOdds π₀ + fitEvidenceDiff R i v + priorDiff gParent gAugmented

/-- The model's marginal prior probability that pattern `i` fits. -/
noncomputable def marginalFitPrior [Fintype ι] [DecidableEq ι] [Fintype X]
    (d : Hidden ι X → ℝ) (i : ι) : ℝ :=
  ∑ h : Hidden ι X, if h.1 i = true then d h else 0

/-- Bayes' rule is logistic addition of prior log odds and fit-evidence
difference. -/
theorem fitPosterior_eq_logistic (R : Readers ι J E X) (i : ι) (v : Verdict)
    (π₀ : ℝ) (hp0 : 0 < π₀) (hp1 : π₀ < 1)
    (htrue : 0 < R.reader i true v) (hfalse : 0 < R.reader i false v) :
    fitPosterior R i v π₀ =
      logistic (fitPriorLogOdds π₀ + fitEvidenceDiff R i v) := by
  have hcomp : 0 < 1 - π₀ := sub_pos.mpr hp1
  rw [fitPosterior, logistic, fitPriorLogOdds, fitEvidenceDiff, Real.exp_add,
    Real.exp_sub, Real.exp_log (div_pos hp0 hcomp), Real.exp_log htrue,
    Real.exp_log hfalse]
  field_simp
  ring

/-- With the two-structure prior proportional to `exp (-G)`, posterior log
odds are the fit-evidence difference plus `gParent - gAugmented`. -/
theorem structuralPosteriorLogOdds_eq (R : Readers ι J E X) (i : ι) (v : Verdict)
    (gParent gAugmented : ℝ) :
    fitEvidenceDiff R i v + Real.log (Real.exp (-gAugmented) / Real.exp (-gParent)) =
      fitEvidenceDiff R i v + priorDiff gParent gAugmented := by
  rw [Real.log_div (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  simp [priorDiff, sub_eq_add_neg, add_comm]

/-- The observed addition has positive posterior log odds. The two `G`
parameters stand for the best build continuation retaining `i` and the best
continuation omitting it; constructing those optima is deliberately deferred. -/
def ImprovesBy (R : Readers ι J E X) (i : ι) (v : Verdict)
    (gParent gAugmented π₀ : ℝ) : Prop :=
  0 < additionLogOdds R i v gParent gAugmented π₀

/-- No candidate pattern has positive addition log odds. -/
def NoAdditionImproves [Fintype ι] (R : Readers ι J E X) (verdict : ι → Verdict)
    (gParent gAugmented prior : ι → ℝ) : Prop :=
  ∀ i, ¬ ImprovesBy R i (verdict i) (gParent i) (gAugmented i) (prior i)

/-- The finite no-improvement hand-over predicate is classically decidable. -/
noncomputable def noAdditionImprovesDecidable [Fintype ι]
    (R : Readers ι J E X) (verdict : ι → Verdict)
    (gParent gAugmented prior : ι → ℝ) :
    Decidable (NoAdditionImproves R verdict gParent gAugmented prior) :=
  Classical.propDecidable _

end DarkTower.AIF.CascadeBuild
