import DarkTower.WarMachine.LifecycleHoleNoVerdict

namespace DarkTower.WarMachine.LifecycleNoVerdictBelief
open LifecycleTurn
open LifecycleHoleAttemptCost (uniform)
open LifecycleHoleChoice (O high)
noncomputable section

/-- For 0 < nu < 1 an attempt can lose its verdict independently of truth.
A return retains the original likelihood. -/
def adapterLikelihoodNV (i : Instrument) (ac rc : CostBucket → ℚ) (nu : ℚ)
    (t : ClaimTruth) (p : Probe) (v : Option ObservationValue) (k : CostBucket) : ℝ :=
  match p, v with
  | .probed, some x => (1 - (nu : ℝ)) * instrumentLikelihood i t x * ac k
  | .probed, none => (nu : ℝ) * ac k
  | .notProbed, _ => adapterLikelihood i ac rc t p v k

variable (i : Instrument) (ac rc : CostBucket → ℚ) (nu : ℚ)

theorem sum_one (ha : ∑ k, ac k = 1) (hr : ∑ k, rc k = 1) (t : ClaimTruth) (p : Probe) :
    ∑ o : O, adapterLikelihoodNV i ac rc nu t p o.1 o.2 = 1 := by
  have a : ∑ k, (ac k : ℝ) = 1 := by exact_mod_cast ha
  have r : ∑ k, (rc k : ℝ) = 1 := by exact_mod_cast hr
  rw [Fintype.sum_prod_type, show (Finset.univ : Finset (Option ObservationValue)) =
    {some .passingWitness, some .recordedMismatch, none} by decide]
  cases p <;> cases t <;>
    simp [adapterLikelihoodNV, adapterLikelihood, instrumentLikelihood, ← Finset.mul_sum, a, r] <;> ring

/-- No positive nu recovers the old table. Its total attempt mass without a verdict was zero. -/
theorem different (ha : ∑ k, ac k = 1) (hn : 0 < nu) (t : ClaimTruth) :
    ∃ k, adapterLikelihoodNV i ac rc nu t .probed none k ≠ adapterLikelihood i ac rc t .probed none k := by
  by_contra! h
  have a : ∑ k, (ac k : ℝ) = 1 := by exact_mod_cast ha
  have z : ∑ k, (nu : ℝ) * ac k = 0 := Finset.sum_eq_zero fun k _ => h k
  rw [← Finset.mul_sum, a, mul_one] at z
  exact (ne_of_gt hn) (by exact_mod_cast z)

def evidence (l : ClaimTruth → ℝ) (prior : ℚ) : ℝ :=
  l .holds * prior + l .fails * (1 - (prior : ℝ))

def posteriorNV (p : Probe) (v : Option ObservationValue) (k : CostBucket) (prior : ℚ) : ℝ :=
  let l t := adapterLikelihoodNV i ac rc nu t p v k
  l .holds * prior / evidence l prior

theorem verdict (v : ObservationValue) (k : CostBucket) (prior : ℚ)
    (h : 0 < evidence (fun t => adapterLikelihoodNV i ac rc nu t .probed (some v) k) prior) :
    posteriorNV i ac rc nu .probed (some v) k prior = bayesClaim i v prior := by
  let f := (1 - (nu : ℝ)) * ac k
  have e : evidence (fun t => adapterLikelihoodNV i ac rc nu t .probed (some v) k) prior =
      f * evidence (fun t => instrumentLikelihood i t v) prior := by
    simp only [evidence, adapterLikelihoodNV, f]
    ring
  rw [e] at h
  have nf : f ≠ 0 := (mul_ne_zero_iff.mp h.ne').1
  unfold posteriorNV
  dsimp only
  rw [e, show adapterLikelihoodNV i ac rc nu .holds .probed (some v) k * (prior : ℝ) =
    f * (instrumentLikelihood i .holds v * (prior : ℝ)) by
      simp only [adapterLikelihoodNV, f]
      ring, mul_div_mul_left _ _ nf]
  rfl

/-- A truth-independent cell gives the prior for every prior, including both endpoints.
Zero-cost-mass cells have no conditional posterior. -/
theorem nothing (p : Probe) (k : CostBucket) (prior : ℚ)
    (h : 0 < adapterLikelihoodNV i ac rc nu .holds p none k) :
    posteriorNV i ac rc nu p none k prior = (prior : ℝ) := by
  let x := adapterLikelihoodNV i ac rc nu .holds p none k
  have e : evidence (fun t => adapterLikelihoodNV i ac rc nu t p none k) prior = x := by
    have eq : adapterLikelihoodNV i ac rc nu .fails p none k = x := by cases p <;> rfl
    simp only [evidence, eq]
    change x * _ + x * _ = x
    ring
  unfold posteriorNV
  dsimp only
  rw [e]
  exact mul_div_cancel_left₀ _ h.ne'

theorem agrees (k : CostBucket) (prior : ℚ) (hn : 0 < nu)
    (ha : 0 < ac k) (hr : 0 < rc k) :
    posteriorNV i ac rc nu .probed none k prior = (prior : ℝ) ∧
    posteriorNV i ac rc nu .notProbed none k prior = (prior : ℝ) := by
  apply And.intro <;> apply nothing
  · change 0 < (nu : ℝ) * ac k
    positivity
  · change 0 < (rc k : ℝ)
    exact_mod_cast hr

theorem impossibleCell (k : CostBucket) (prior : ℚ) (ha : ac k = 0) :
    evidence (fun t => adapterLikelihoodNV i ac rc nu t .probed none k) prior = 0 := by
  simp [evidence, adapterLikelihoodNV, ha]

def NoVerdictBelief (a b : LifecycleState) : Prop :=
  BeliefsUnchanged a b ∧ TypingBeliefsUnchanged a b

def NoVerdictObligations (c : LifecycleClickFacts) (id : HoleId) (k : CostBucket) : Prop :=
  c.selectedAction = .attemptFill id ∧ c.received = .nothing k ∧ NoVerdictBelief c.before c.after

theorem disjoint (c : LifecycleClickFacts) (id : HoleId) (k : CostBucket)
    (h : NoVerdictObligations c id k) : ¬ OutcomeObligations c :=
  LifecycleHoleNoVerdict.noAttemptOutcome c id k h.1 h.2.1

/-- The legacy outcome slot has no no-verdict constructor. Its placeholder is
ignored by the new rule, which checks the selected action, receipt and beliefs. -/
def click : LifecycleClickFacts :=
  Examples.base (Examples.state (1/2)) (Examples.state (1/2)) (.nothing .low)
    Examples.operatorClick.outcome (.attemptFill "r") 3

theorem admitted : NoVerdictObligations click "r" .low :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem refused : ¬ OutcomeObligations click := disjoint click "r" .low admitted

def tool : Instrument := Examples.instrument (9/10) (by norm_num) (by norm_num)

theorem examplePosteriors (k : CostBucket) :
    posteriorNV tool uniform.mass uniform.mass (1/23) .probed (some .passingWitness) k (1/2) = 9/10 ∧
    posteriorNV tool uniform.mass uniform.mass (1/23) .probed none k (1/2) = 1/2 ∧
    posteriorNV tool uniform.mass uniform.mass (1/23) .notProbed none k (1/2) = 1/2 := by
  norm_num [posteriorNV, evidence, adapterLikelihoodNV, adapterLikelihood, uniform, tool,
    Examples.instrument, instrumentLikelihood]

/-- Tying nu to the total no-verdict weight is claude-67's reading. The floor also
adds to verdict cells. At q = 3/4 the pass cell is 4/23 rather than
(22/23) * (3/16), yielding a deficit of 1/184. -/
theorem floorMass :
    (∑ k, LifecycleHoleStartCounts.floored 10 (1/8)
      (LifecycleHoleAttemptCost.attemptWith "A4" high uniform) (none, k) /
      ∑ x, LifecycleHoleStartCounts.floored 10 (1/8)
        (LifecycleHoleAttemptCost.attemptWith "A4" high uniform) x) = 1/23 := by
  rw [(LifecycleHoleStartRisk.noVerdict 10 (1/8) (by norm_num) (by norm_num) "A4" high uniform).2]
  norm_num

theorem discrepancy (k : CostBucket) :
    (LifecycleHoleStartRisk.forecast LifecycleHoleNovelty.A).predicted.p (some .passingWitness, k) -
      (22/23) * (3/16) = -(1/184) := by
  have cell := (LifecycleHoleStartRisk.cells k).1.1
  dsimp only at cell
  rw [cell]
  norm_num

end
end DarkTower.WarMachine.LifecycleNoVerdictBelief
