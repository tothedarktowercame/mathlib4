import DarkTower.WarMachine.BenefitBelief

/-!
# R1 re-described: beliefs about hidden states, updated from observed records

**Superseded in part (2026-11-25, literature check):** carrying the *current* state in
Dirichlet counts is not the literature's form (counts are `d`, the prior over a trial's
initial state, Da Costa 2020 App. A.1). The state belief is now the slow level of a deep
temporal model, `R1DeepTemporal`. Still used from here: `Rung`, `climb`, `predictRung`,
`withRung`, `risk_with_rung`. See `~/notes/claude-14/causal/R1-literature-alignment-2026-11-25.md`.

The B17 worked example (futon3c `holes/missions/M-cascade-live-causal.md`, "B17 as a
cookie-jar case", Joe 2026-11-25) keeps three things apart:

* **observations** are records: dated, sourced, raw ("jarohen replied on #5637",
  "no citing commit found"). A rung or a causal link is never observed;
* **hidden states** are what is true but unseen: where a benefit stands (its rung),
  and how strongly one thing brings about another (a causal link's reliability);
* **the model** links them: `A` says how a hidden state shows up in records; `B` says
  how one thing brings about another (`BenefitFactoredG.jointTransition`).

R1 holds beliefs about hidden states only, in two parts:

* **R1-state** (`BenefitBelief.R1`): Dirichlet counts over rungs, per benefit;
* **R1-cause** (`CauseBelief`): Beta counts per causal link; θ is their mean.

Both are updated from the same records:

* `observeRecord`: a record of kind `o` is read through `A`; the posterior over rungs
  (`posterior`) is added to the counts (Da Costa et al. 2020 eq. 21 with the state
  posterior as `s`, as in `DirichletLearning.step`). Precision rises by one
  (`observeRecord_total`); the new mean is the old counts plus the posterior
  (`observeRecord_mean`).
* A record whose likelihood is the same at every rung moves nothing but precision
  (`uninformative_keeps_mean`): agreement that would have been seen whatever the truth
  is not evidence. A second reading by the same means is this case.
* A record that pins one rung reduces to `BenefitBelief.observe`
  (`pinning_record_is_observe`): the old rule is the special case, not the rule.
* Absence is a record kind like any other (e.g. "no trace found"); it is weak exactly
  when its likelihood is nearly flat, and then it moves the mean little.
* `creditLink`: a trial of a causal link credits the link with weight `w`, the
  posterior probability that the effect occurred; θ moves toward `w` by `1/(n+1)` of
  the gap (`creditLink_theta`).
* `creditOrdered`: the cookie-jar rule. A trial counts only when the cause's record
  precedes the effect's; an effect recorded before its supposed cause leaves the link's
  belief untouched (`effect_before_cause_no_credit`).
-/

namespace DarkTower.WarMachine.R1Records

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.BenefitBelief

noncomputable section

/-! ## R1-state: records through A -/

variable {B O : Type*}

/-- The probability of seeing a record of kind `o`, under R1's belief about `b`. -/
def evidence (r : R1 B) (b : B) (A : ProbabilityKernel Rung O) (o : O) : ℝ :=
  ∑ k, (belief r b).mass () k * A.mass k o

/-- The posterior over rungs after a record of kind `o` (Bayes through `A`). -/
def posterior (r : R1 B) (b : B) (A : ProbabilityKernel Rung O) (o : O) (k : Rung) : ℝ :=
  (belief r b).mass () k * A.mass k o / evidence r b A o

theorem posterior_nonneg (r : R1 B) (b : B) (A : ProbabilityKernel Rung O) (o : O) (k : Rung) :
    0 ≤ posterior r b A o k :=
  div_nonneg (mul_nonneg ((belief r b).nonnegative () k) (A.nonnegative k o))
    (Finset.sum_nonneg fun j _ => mul_nonneg ((belief r b).nonnegative () j) (A.nonnegative j o))

theorem posterior_sum (r : R1 B) (b : B) (A : ProbabilityKernel Rung O) (o : O)
    (hZ : 0 < evidence r b A o) : ∑ k, posterior r b A o k = 1 := by
  unfold posterior
  rw [← Finset.sum_div]
  exact div_self hZ.ne'

variable [DecidableEq B]

/-- Observing a record: add the posterior over rungs to the benefit's counts. -/
def observeRecord (r : R1 B) (b : B) (A : ProbabilityKernel Rung O) (o : O) : R1 B where
  counts := fun b' k => if b' = b then r.counts b' k + posterior r b A o k else r.counts b' k
  pos := by
    intro b' k
    split_ifs with h
    · subst h; linarith [r.pos b' k, posterior_nonneg r b' A o k]
    · exact r.pos b' k

/-- Precision rises by one per informative record. -/
theorem observeRecord_total (r : R1 B) (b : B) (A : ProbabilityKernel Rung O) (o : O)
    (hZ : 0 < evidence r b A o) :
    total (observeRecord r b A o) b = total r b + 1 := by
  unfold total observeRecord
  simp only [if_true]
  rw [Finset.sum_add_distrib, posterior_sum r b A o hZ]

/-- The new mean: old counts plus the posterior, over the new precision. -/
theorem observeRecord_mean (r : R1 B) (b : B) (A : ProbabilityKernel Rung O) (o : O)
    (hZ : 0 < evidence r b A o) (k : Rung) :
    (belief (observeRecord r b A o) b).mass () k =
      (r.counts b k + posterior r b A o k) / (total r b + 1) := by
  show (observeRecord r b A o).counts b k / total (observeRecord r b A o) b = _
  rw [observeRecord_total r b A o hZ]
  simp [observeRecord]

/-- **Agreement that would be seen whatever the truth is not evidence.** If a record
is equally likely at every rung, the mean does not move; only precision rises. -/
theorem uninformative_keeps_mean (r : R1 B) (b : B) (A : ProbabilityKernel Rung O) (o : O)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (hflat : ∀ k, A.mass k o = ℓ) (k : Rung) :
    (belief (observeRecord r b A o) b).mass () k = (belief r b).mass () k := by
  have hZ : evidence r b A o = ℓ := by
    unfold evidence
    simp_rw [hflat, ← Finset.sum_mul, kernel_sum (belief r b) (), one_mul]
  have hpost : posterior r b A o k = (belief r b).mass () k := by
    unfold posterior; rw [hZ, hflat k]; field_simp
  rw [observeRecord_mean r b A o (by rw [hZ]; exact hℓ), hpost]
  have hT := total_pos r b
  show (r.counts b k + r.counts b k / total r b) / (total r b + 1) = r.counts b k / total r b
  field_simp

/-- **The old rule is a special case.** A record that can only be seen at rung `k`
adds exactly one count there, as `BenefitBelief.observe` does. -/
theorem pinning_record_is_observe (r : R1 B) (b : B) (A : ProbabilityKernel Rung O) (o : O)
    (k : Rung) (hk : 0 < A.mass k o) (hpin : ∀ j, j ≠ k → A.mass j o = 0) :
    (observeRecord r b A o).counts = (observe r b k).counts := by
  have hZ : evidence r b A o = (belief r b).mass () k * A.mass k o := by
    unfold evidence
    rw [Finset.sum_eq_single k]
    · intro j _ hj; rw [hpin j hj, mul_zero]
    · simp
  have hbk := belief_mass_pos r b k
  funext b' j
  by_cases hb : b' = b
  · subst hb
    by_cases hj : j = k
    · subst hj
      simp only [observeRecord, observe, if_true, and_self]
      unfold posterior; rw [hZ, div_self (mul_pos hbk hk).ne']
    · simp only [observeRecord, observe, if_true, true_and, hj, if_false]
      unfold posterior; rw [hpin j hj]; simp
  · simp [observeRecord, observe, hb]

end

/-! ## R1-cause: belief about causal links -/

noncomputable section

variable {E : Type*} [DecidableEq E]

/-- Beta counts per causal link: (support, against), both positive. -/
structure CauseBelief (E : Type*) where
  counts : E → ℝ × ℝ
  pos : ∀ e, 0 < (counts e).1 ∧ 0 < (counts e).2

/-- θ: the link's reliability, the Beta mean. -/
def theta (c : CauseBelief E) (e : E) : ℝ := (c.counts e).1 / ((c.counts e).1 + (c.counts e).2)

/-- One trial of link `e`, crediting the effect with weight `w ∈ [0, 1]`: the posterior
probability (from R1-state) that the effect occurred. -/
def creditLink (c : CauseBelief E) (e : E) (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    CauseBelief E where
  counts := fun e' => if e' = e then ((c.counts e').1 + w, (c.counts e').2 + (1 - w))
    else c.counts e'
  pos := by
    intro e'
    split_ifs with h
    · exact ⟨by linarith [(c.pos e').1], by linarith [(c.pos e').2]⟩
    · exact c.pos e'

/-- θ moves toward the credited weight by `1/(n+1)` of the gap, where `n` is the
link's evidence so far. -/
theorem creditLink_theta (c : CauseBelief E) (e : E) (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    theta (creditLink c e w h0 h1) e =
      theta c e + (w - theta c e) / ((c.counts e).1 + (c.counts e).2 + 1) := by
  have ha := (c.pos e).1
  have hb := (c.pos e).2
  simp only [theta, creditLink, if_true]
  have hden : (c.counts e).1 + w + ((c.counts e).2 + (1 - w)) =
      (c.counts e).1 + (c.counts e).2 + 1 := by ring
  rw [hden]
  have hT : (c.counts e).1 + (c.counts e).2 ≠ 0 := by linarith
  have hT1 : (c.counts e).1 + (c.counts e).2 + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **The cookie-jar rule.** A trial counts only if the cause's record precedes the
effect's. -/
def creditOrdered (c : CauseBelief E) (e : E) (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (causeAt effectAt : ℕ) : CauseBelief E :=
  if causeAt < effectAt then creditLink c e w h0 h1 else c

theorem effect_before_cause_no_credit (c : CauseBelief E) (e : E) (w : ℝ) (h0 : 0 ≤ w)
    (h1 : w ≤ 1) (causeAt effectAt : ℕ) (h : effectAt ≤ causeAt) :
    creditOrdered c e w h0 h1 causeAt effectAt = c := by
  simp [creditOrdered, not_lt.mpr h]

end
end DarkTower.WarMachine.R1Records
