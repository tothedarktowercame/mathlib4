import DarkTower.WarMachine.BenefitFactoredG

/-!
# R1 in the deep temporal form

Literature check of 2026-11-25 (`~/notes/claude-14/causal/R1-literature-alignment-2026-11-25.md`)
found that `BenefitBelief` carried "where a benefit stands now" in Dirichlet counts, which in
the literature are `d`, the prior over where a *trial starts*, learnt across trials
(Da Costa et al. 2020, App. A.1, eq. 27-28, 33). The literature's form for a slowly changing
state carried across fast trials is the deep temporal model (Parr, Pezzulo & Friston 2022,
ch. 7, fig. 7.12: a slow level whose states "are not directly observed. Instead, they form
empirical priors for the lower level"). Benefits change slowly; War Machine clicks are fast.

So, in this module:

* **R1-state is the slow level's belief** over each benefit's rung: a categorical
  distribution (`SlowBelief`), with the number of clicks folded into it.
* **Each click starts from it**: the click's prior over the rung is the slow belief, its
  empirical prior D (`clickInitial`, `clickInitial_rung_marginal`, by
  `BenefitFactoredG.jointInitial`'s construction with the slow belief in place of counts).
* **A click's records update it once**, through each channel's likelihood A, by Bayes
  (Da Costa eq. 8 at τ = 1 with D the empirical prior): `update`. Records are taken as
  conditionally independent given the rung, so their likelihoods multiply; updating record
  by record gives the same belief as updating with all of them at once (`update_cons`), so
  no record is counted twice.
* A record with the same likelihood at every rung changes nothing (`update_flat`); a record
  seen only at one rung makes that rung certain (`update_pinned`).
* **R1-cause is learnt, per source rung** (Da Costa eq. 30, 32: one Dirichlet per column of
  B, `bu = bu + Σ sτ ⊗ sτ−1`): `CauseCounts` holds (climb, stay) counts for each link and
  each starting rung; `learn` adds the slow belief's mass on the starting rung times the
  click's posterior that the climb occurred. Other columns are untouched (`learn_other_col`);
  θ for the credited column moves toward the evidence (`learn_theta`).
* When A itself is learnt (Dirichlet `a`), inference uses `E[log A] = ψ(a) − ψ(a0)` in
  place of `log A` (Da Costa notation table). Here A is given, so `update` uses A directly.
-/

namespace DarkTower.WarMachine.R1DeepTemporal

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.OutcomeModalities
open DarkTower.WarMachine.BenefitBelief

noncomputable section

/-! ## R1-state: the slow level's belief -/

/-- A belief over rungs: nonnegative, summing to one. -/
structure SlowBelief where
  p : Rung → ℝ
  nonneg : ∀ k, 0 ≤ p k
  sum_one : ∑ k, p k = 1

/-- The slow belief as a kernel, for use as a click's empirical prior. -/
def SlowBelief.kernel (s : SlowBelief) : ProbabilityKernel Unit Rung :=
  finiteKernel (fun _ k => s.p k) (fun _ k => s.nonneg k) (fun _ => s.sum_one)

/-- **A click starts from R1.** The click's initial belief over its lane state and the
benefit's rung is the lane's own belief times the slow belief (the empirical prior). -/
def clickInitial {X : Type*} [Fintype X] (q : ProbabilityKernel Unit X) (s : SlowBelief) :
    ProbabilityKernel Unit (X × Rung) :=
  prodKernel q s.kernel

theorem clickInitial_rung_marginal {X : Type*} [Fintype X] (q : ProbabilityKernel Unit X)
    (s : SlowBelief) (k : Rung) :
    ∑ x, (clickInitial q s).mass () (x, k) = s.p k := by
  simp [clickInitial, SlowBelief.kernel, finiteKernel, ← Finset.sum_mul, kernel_sum q ()]

variable {O : Type*}

/-- The joint likelihood of a click's records at rung `k` (conditionally independent). -/
def lik (A : ProbabilityKernel Rung O) (os : List O) (k : Rung) : ℝ :=
  (os.map (fun o => A.mass k o)).prod

theorem lik_nonneg (A : ProbabilityKernel Rung O) (os : List O) (k : Rung) : 0 ≤ lik A os k := by
  unfold lik
  apply List.prod_nonneg
  intro x hx
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hx
  exact A.nonnegative k o

/-- The evidence for a click's records under belief `p`. -/
def evid (p : Rung → ℝ) (A : ProbabilityKernel Rung O) (os : List O) : ℝ :=
  ∑ k, p k * lik A os k

/-- The posterior over rungs after a click's records (Bayes, once). -/
def post (p : Rung → ℝ) (A : ProbabilityKernel Rung O) (os : List O) (k : Rung) : ℝ :=
  p k * lik A os k / evid p A os

theorem post_sum (p : Rung → ℝ) (A : ProbabilityKernel Rung O) (os : List O)
    (hZ : 0 < evid p A os) : ∑ k, post p A os k = 1 := by
  unfold post; rw [← Finset.sum_div]; exact div_self hZ.ne'

/-- Update the slow belief with a click's records. -/
def update (s : SlowBelief) (A : ProbabilityKernel Rung O) (os : List O)
    (hZ : 0 < evid s.p A os) : SlowBelief where
  p := post s.p A os
  nonneg := fun k => div_nonneg (mul_nonneg (s.nonneg k) (lik_nonneg A os k)) hZ.le
  sum_one := post_sum s.p A os hZ

theorem update_nil (s : SlowBelief) (A : ProbabilityKernel Rung O)
    (hZ : 0 < evid s.p A []) : (update s A [] hZ).p = s.p := by
  funext k
  have h1 : evid s.p A [] = 1 := by simp [evid, lik, s.sum_one]
  simp [update, post, lik, h1]

/-- **No record counts twice.** Updating with one record and then the rest gives the same
belief as updating with all of them together. -/
theorem update_cons (s : SlowBelief) (A : ProbabilityKernel Rung O) (o : O) (os : List O)
    (h1 : 0 < evid s.p A [o]) (h2 : 0 < evid (update s A [o] h1).p A os)
    (h12 : 0 < evid s.p A (o :: os)) :
    (update (update s A [o] h1) A os h2).p = (update s A (o :: os) h12).p := by
  funext k
  have hlik : ∀ j, lik A (o :: os) j = A.mass j o * lik A os j := by intro j; simp [lik]
  have hpost1 : ∀ j, (update s A [o] h1).p j = s.p j * A.mass j o / evid s.p A [o] := by
    intro j; simp [update, post, lik]
  obtain ⟨Z1, hZ⟩ : ∃ Z1, evid s.p A [o] = Z1 := ⟨_, rfl⟩
  have hZne : Z1 ≠ 0 := by rw [← hZ]; exact h1.ne'
  simp only [hZ] at hpost1
  have hev2 : evid (update s A [o] h1).p A os = evid s.p A (o :: os) / Z1 := by
    rw [eq_div_iff hZne]
    show (∑ j, (update s A [o] h1).p j * lik A os j) * Z1 = ∑ j, s.p j * lik A (o :: os) j
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j _
    rw [hpost1, hlik]; field_simp
  have hZ12 : evid s.p A (o :: os) ≠ 0 := h12.ne'
  show (update s A [o] h1).p k * lik A os k / evid (update s A [o] h1).p A os =
    s.p k * lik A (o :: os) k / evid s.p A (o :: os)
  rw [hev2, hpost1, hlik]
  field_simp

/-- A record equally likely at every rung leaves the belief unchanged. -/
theorem update_flat (s : SlowBelief) (A : ProbabilityKernel Rung O) (o : O) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (hflat : ∀ k, A.mass k o = ℓ) (hZ : 0 < evid s.p A [o]) :
    (update s A [o] hZ).p = s.p := by
  have hev : evid s.p A [o] = ℓ := by
    simp [evid, lik, hflat, ← Finset.sum_mul, s.sum_one]
  funext k
  simp only [update, post, hev]
  simp [lik, hflat]
  field_simp

/-- A record seen only at rung `k` makes `k` certain. -/
theorem update_pinned (s : SlowBelief) (A : ProbabilityKernel Rung O) (o : O) (k : Rung)
    (hpin : ∀ j, j ≠ k → A.mass j o = 0) (hZ : 0 < evid s.p A [o]) (j : Rung) :
    (update s A [o] hZ).p j = if j = k then 1 else 0 := by
  have hev : evid s.p A [o] = s.p k * A.mass k o := by
    unfold evid
    rw [Finset.sum_eq_single k]
    · simp [lik]
    · intro i _ hi; simp [lik, hpin i hi]
    · simp
  by_cases hj : j = k
  · subst hj
    simp only [update, post, if_true]
    rw [hev]; simp only [lik, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact div_self (by rw [← hev]; exact hZ.ne')
  · simp [update, post, hj, lik, hpin j hj]

/-- The slow level's prediction between clicks: with probability `pD` the work delivers and
the benefit climbs (`BenefitBelief.climb`); otherwise it stays. -/
def predict (s : SlowBelief) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (pD : ℝ) (k : Rung) : ℝ :=
  pD * (push s.kernel (climb θ h0 h1)).mass () k + (1 - pD) * s.p k

/-! ## R1-cause: learnt per source rung -/

variable {E : Type*} [DecidableEq E]

/-- (climb, stay) counts for each causal link and each starting rung: one Dirichlet (here
Beta) per column of B. -/
structure CauseCounts (E : Type*) where
  counts : E → Rung → ℝ × ℝ
  pos : ∀ e k, 0 < (counts e k).1 ∧ 0 < (counts e k).2

/-- θ for link `e` from starting rung `k`. -/
def theta (c : CauseCounts E) (e : E) (k : Rung) : ℝ :=
  (c.counts e k).1 / ((c.counts e k).1 + (c.counts e k).2)

/-- Learning after a click (eq. 32, `b = b + sτ ⊗ sτ−1`): column `k` of link `e` gains
`sPrev k · w` climbs and `sPrev k · (1 − w)` stays, where `sPrev` is the slow belief
before the click and `w` the posterior that the climb occurred. -/
def learn (c : CauseCounts E) (e : E) (sPrev : SlowBelief) (w : ℝ) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    CauseCounts E where
  counts := fun e' k => if e' = e then
      ((c.counts e' k).1 + sPrev.p k * w, (c.counts e' k).2 + sPrev.p k * (1 - w))
    else c.counts e' k
  pos := by
    intro e' k
    split_ifs
    · exact ⟨by nlinarith [(c.pos e' k).1, sPrev.nonneg k],
        by nlinarith [(c.pos e' k).2, sPrev.nonneg k]⟩
    · exact c.pos e' k

theorem learn_other_link (c : CauseCounts E) (e e' : E) (sPrev : SlowBelief) (w : ℝ)
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (h : e' ≠ e) (k : Rung) :
    (learn c e sPrev w h0 h1).counts e' k = c.counts e' k := by
  simp [learn, h]

/-- A starting rung the slow belief rules out gains nothing. -/
theorem learn_other_col (c : CauseCounts E) (e : E) (sPrev : SlowBelief) (w : ℝ)
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (k : Rung) (hk : sPrev.p k = 0) :
    (learn c e sPrev w h0 h1).counts e k = c.counts e k := by
  simp [learn, hk]

/-- θ for the credited column moves toward `w` in proportion to the belief in that column. -/
theorem learn_theta (c : CauseCounts E) (e : E) (sPrev : SlowBelief) (w : ℝ)
    (h0 : 0 ≤ w) (h1 : w ≤ 1) (k : Rung) :
    theta (learn c e sPrev w h0 h1) e k =
      theta c e k + sPrev.p k * (w - theta c e k) /
        ((c.counts e k).1 + (c.counts e k).2 + sPrev.p k) := by
  have ha := (c.pos e k).1
  have hb := (c.pos e k).2
  have hs := sPrev.nonneg k
  simp only [theta, learn, if_true]
  have hden : (c.counts e k).1 + sPrev.p k * w + ((c.counts e k).2 + sPrev.p k * (1 - w)) =
      (c.counts e k).1 + (c.counts e k).2 + sPrev.p k := by ring
  rw [hden]
  have hT : (c.counts e k).1 + (c.counts e k).2 ≠ 0 := by linarith
  have hT1 : (c.counts e k).1 + (c.counts e k).2 + sPrev.p k ≠ 0 := by linarith
  field_simp
  ring

end
end DarkTower.WarMachine.R1DeepTemporal
