import DarkTower.AIF.Forgetting
import DarkTower.AIF.LikelihoodPrecision

/-!
# Learning on allowed entries

One row is an outcome column of a, a successor row of b, or the start d.
The count, its support and the readout follow Concentrations.model. We use
the same prefix statistics as learnSoftUpTo and the same order as
learnForgetting. The only new decision is what to do outside the support.

Proposal for review: drop an increment there, without redistributing it.
A product of smoothed marginals can put weight on a forbidden pair even
when every path obeys B. Refusing the run would discard its legal evidence.
Dropping loses the forbidden part of the statistic, so the total added can
be smaller than the number of moves times the rate. This does not turn the
product into a joint posterior. An observed impossible event still needs
the run's own evidence check.

The same row works for c. The present Concentrations requires positive c
and the preference check requires positive probabilities. Habit e already
allows zeros. Keeping a forbidden policy at zero would require the same
restriction on its increment. This file changes neither table.

QTempered would need the support and a log certificate for each allowed
entry only, exact zeros elsewhere and a partition over the allowed entries.
At zero precision we take a uniform law on those entries. This agrees with
Modal.temper at positive precision, and at zero on full support. To mute
a whole kind without state information, the supports must agree across
states. The count check here does not certify a run or its logarithms.
-/

namespace DarkTower.AIF.SupportLearning

open PolicyPrecision PolicyRollout PolicySelection
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The support is part of the data. A zero is not a small positive count. -/
structure Row (I : Type*) where
  allowed : Finset I
  inhabited : allowed.Nonempty
  count : I → ℝ
  pos : ∀ i ∈ allowed, 0 < count i
  off : ∀ i ∉ allowed, count i = 0

namespace Row

variable (r : Row I)

omit [Fintype I] [DecidableEq I] in
theorem ext {p q : Row I} (a : p.allowed = q.allowed) (b : p.count = q.count) : p = q := by
  cases p; cases q; cases a; cases b; rfl

omit [Fintype I] in
theorem nonneg (i : I) : 0 ≤ r.count i := by
  by_cases h : i ∈ r.allowed
  · exact (r.pos i h).le
  · exact (r.off i h).ge

omit [Fintype I] [DecidableEq I] in
theorem positive (i : I) : 0 < r.count i ↔ i ∈ r.allowed := by
  refine ⟨fun h => by_contra fun hn => h.ne' (r.off i hn), r.pos i⟩

def total := ∑ i, r.count i

theorem total_pos : 0 < r.total := by
  obtain ⟨i, hi⟩ := r.inhabited
  exact Finset.sum_pos' (fun j _ => r.nonneg j) ⟨i, Finset.mem_univ _, r.pos i hi⟩

def law (i : I) := r.count i / r.total

theorem law_nonneg (i : I) : 0 ≤ r.law i := div_nonneg (r.nonneg i) r.total_pos.le

theorem law_sum : ∑ i, r.law i = 1 := by
  unfold law
  rw [← Finset.sum_div]
  exact div_self r.total_pos.ne'

theorem law_zero (i : I) : r.law i = 0 ↔ i ∉ r.allowed := by
  rw [law, div_eq_zero_iff, or_iff_left r.total_pos.ne']
  exact ⟨fun h hi => (r.pos i hi).ne' h, r.off i⟩

/-- The scalar part of learnForgetting, shared with the rational check. -/
def cell {F : Type*} [Add F] [Mul F] [Zero F] (m : Finset I) (ω : F)
    (old inc : I → F) (i : I) :=
  if i ∈ m then ω * old i + inc i else 0

def update (ω : ForgetRate) (inc : I → ℝ) (h : ∀ i, 0 ≤ inc i) : Row I where
  allowed := r.allowed
  inhabited := r.inhabited
  count := cell r.allowed ω.val r.count inc
  pos i hi := by
    rw [cell, if_pos hi]
    exact add_pos_of_pos_of_nonneg (mul_pos ω.pos (r.pos i hi)) (h i)
  off i hi := if_neg hi

omit [Fintype I] in
theorem keeps (ω : ForgetRate) (inc : I → ℝ) (h : ∀ i, 0 ≤ inc i) (i : I) :
    0 < (r.update ω inc h).count i ↔ i ∈ r.allowed :=
  (r.update ω inc h).positive i

theorem full (ω : ForgetRate) (inc : I → ℝ) (h : ∀ i, 0 ≤ inc i)
    (all : r.allowed = Finset.univ) (i : I) :
    (r.update ω inc h).count i = ω.val * r.count i + inc i := by
  simp [update, cell, all]

/-- The discarded mass, in count units. Refusal would require this to vanish. -/
def dropped (inc : I → ℝ) := ∑ i ∈ r.allowedᶜ, inc i

theorem balance (ω : ForgetRate) (inc : I → ℝ) (h : ∀ i, 0 ≤ inc i) :
    (r.update ω inc h).total + r.dropped inc = ω.val * r.total + ∑ i, inc i := by
  unfold total dropped
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i, ((r.update ω inc h).count i + if i ∈ r.allowedᶜ then inc i else 0) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      congr 1
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext; simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ r.allowed
      · simp [update, cell, hi]
      · simp [update, cell, hi, r.off i hi]

theorem single (i : I) (one : r.allowed = {i}) (j : I) :
    r.law j = if j = i then 1 else 0 := by
  by_cases eq : j = i
  · subst j
    rw [if_pos rfl, law, total, Finset.sum_eq_single i]
    · exact div_self (r.pos i (by simp [one])).ne'
    · intro k _ h
      exact r.off k (by simp [one, h])
    · simp
  · rw [if_neg eq, law_zero]
    simp [one, eq]

theorem single_update (i : I) (one : r.allowed = {i}) (ω : ForgetRate)
    (inc : I → ℝ) (h : ∀ j, 0 ≤ inc j) :
    (r.update ω inc h).law = r.law := by
  funext j
  rw [(r.update ω inc h).single i one, r.single i one]

/-- Concentrations.trial's novelty. The zero off support is a placeholder
for a term with zero predictive mass, where no reciprocal is needed. -/
def novelty (i : I) :=
  if i ∈ r.allowed then (1 / r.count i - 1 / r.total) / 2 else 0

theorem novelty_nonneg (i : I) : 0 ≤ r.novelty i := by
  unfold novelty
  split
  · rename_i hi
    have le : r.count i ≤ r.total :=
      Finset.single_le_sum (fun j _ => r.nonneg j) (Finset.mem_univ i)
    exact div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (r.pos i hi) le)) (by norm_num)
  · exact le_rfl

theorem novelty_off (i : I) (hi : i ∉ r.allowed) :
    r.law i * r.novelty i = 0 := by rw [(r.law_zero i).mpr hi, zero_mul]

/-- Modal.temper restricted to the allowed outcomes, including at ζ = 0. -/
def powered (ζ : ℝ) (i : I) := if i ∈ r.allowed then r.law i ^ ζ else 0

theorem powered_pos (ζ : ℝ) (i : I) (hi : i ∈ r.allowed) : 0 < r.powered ζ i := by
  rw [powered, if_pos hi]
  exact Real.rpow_pos_of_pos (div_pos (r.pos i hi) r.total_pos) _

def temper (ζ : ℝ) : Row I where
  allowed := r.allowed
  inhabited := r.inhabited
  count := r.powered ζ
  pos := r.powered_pos ζ
  off _ hi := if_neg hi

theorem temper_one : (r.temper 1).law = r.law := by
  have eq : (r.temper 1).count = r.law := by
    funext i
    by_cases h : i ∈ r.allowed
    · simp [temper, powered, h]
    · simp [temper, powered, h, (r.law_zero i).mpr h]
  funext i
  rw [law, total, eq, r.law_sum, div_one]

theorem temper_support (ζ : ℝ) (i : I) :
    (r.temper ζ).law i = 0 ↔ i ∉ r.allowed := (r.temper ζ).law_zero i

theorem temper_dense (ζ : ℝ) (h : 0 < ζ ∨ r.allowed = Finset.univ) (i : I) :
    (r.temper ζ).law i = r.law i ^ ζ / ∑ j, r.law j ^ ζ := by
  have eq : (r.temper ζ).count = fun j => r.law j ^ ζ := by
    funext j
    by_cases hj : j ∈ r.allowed
    · simp [temper, powered, hj]
    · have hp : 0 < ζ := h.resolve_right fun he => hj (he ▸ Finset.mem_univ j)
      simp [temper, powered, hj, (r.law_zero j).mpr hj, Real.zero_rpow hp.ne']
  rw [law, total, eq]

end Row

/-- The three count tables of Concentrations. Each has its own support. -/
structure Tables (S O U : Type*) where
  a : S → Row O
  b : U → S → Row S
  d : Row S

namespace Tables

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] {T : ℕ} (c : Tables S O U)

def model : ForwardModel S O U where
  A s := (c.a s).law
  A_nonneg s := (c.a s).law_nonneg
  A_colsum s := (c.a s).law_sum
  B u s := (c.b u s).law
  B_nonneg u s := (c.b u s).law_nonneg
  B_rowsum u s := (c.b u s).law_sum
  q₀ := c.d.law
  q₀_nonneg := c.d.law_nonneg
  q₀_sum := c.d.law_sum

/-- As in Concentrations.trial, with c and e supplied as before. -/
def trial (C : Preference O) (E : Habit (Policy U T)) (β : PolicyTemperature)
    (hT : 0 < T) : Trial S O U T where
  gen := ⟨c.model, C, E⟩
  betaPrior := β
  horizon_pos := hT
  novelty o s := (c.a s).novelty o
  novelty_nonneg o s := (c.a s).novelty_nonneg o

/-- The increment in DirichletLearning.accumulate_conc, including η
already present in softPairsUpTo. -/
def pairs (ts : DirichletLearning.Trial O S) (s : S) (o : O) :=
  (ts.map fun p => p.1 o * p.2 s).sum

omit [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O] in
theorem pairs_nonneg (ts : DirichletLearning.Trial O S)
    (h : DirichletLearning.TrialNonneg ts) (s : S) (o : O) : 0 ≤ pairs ts s o := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg ((h p hp).1 o) ((h p hp).2 s)

variable (x : Trial S O U T) (η : ℝ) (hη : 0 ≤ η) (ρ : ForgetRates)
  {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s j, 0 ≤ K s j)
  (ξ : ℕ → Ω → ℝ) (ℓ : ℕ → O → ℝ) (hℓ : ∀ t o, 0 ≤ ℓ t o)
  (β : PolicyTemperature) (n : ℕ)

/-- Concentrations.learnForgetting on a, b and d. The prefix ends at n.
Only steps strictly before n contribute transitions. There is no η on d. -/
def learnForgetting : Tables S O U where
  a s := (c.a s).update ρ.a (pairs (x.softPairsUpTo K hK ξ ℓ β n η) s)
    (pairs_nonneg _ (x.softPairsUpTo_nonneg K hK ξ ℓ hℓ β n η hη) s)
  b u s := (c.b u s).update ρ.b (fun z => η * x.softTransitionCountUpTo K hK ξ β n u s z)
    (fun z => mul_nonneg hη (x.softTransitionCountUpTo_nonneg K hK ξ β n u s z))
  d := c.d.update ρ.d (x.softStateEstimateUpTo K hK ξ β n 0)
    (x.softStateEstimateUpTo_nonneg K hK ξ β n 0)

include hη hℓ in
theorem keeps :
    let t := c.learnForgetting x η hη ρ K hK ξ ℓ hℓ β n
    (∀ s o, 0 < (t.a s).count o ↔ o ∈ (c.a s).allowed) ∧
    (∀ u s z, 0 < (t.b u s).count z ↔ z ∈ (c.b u s).allowed) ∧
    (∀ s, 0 < t.d.count s ↔ s ∈ c.d.allowed) :=
  ⟨fun s o => ((c.learnForgetting x η hη ρ K hK ξ ℓ hℓ β n).a s).positive o,
    fun u s z => ((c.learnForgetting x η hη ρ K hK ξ ℓ hℓ β n).b u s).positive z,
    fun s => (c.learnForgetting x η hη ρ K hK ξ ℓ hℓ β n).d.positive s⟩

include hη hℓ in
theorem zero_moves (u : U) (s z : S) :
    ((c.learnForgetting x η hη ρ K hK ξ ℓ hℓ β 0).b u s).count z =
      ρ.b.val * (c.b u s).count z := by
  by_cases h : z ∈ (c.b u s).allowed
  · simp [learnForgetting, Row.update, Row.cell, h, x.softTransitionCountUpTo_zero]
  · simp [learnForgetting, Row.update, Row.cell, h, (c.b u s).off z h]

/-- With the trial's own B, a forbidden count vanishes exactly when
no positively weighted policy using the move has both marginal factors
positive at the indicated times. This is stronger than path legality. -/
theorem forbidden_count (u : U) (s z : S) (same : x.gen.model.B = c.model.B)
    (forbidden : z ∉ (c.b u s).allowed) :
    x.gen.model.B u s z = 0 ∧
    (x.softTransitionCountUpTo K hK ξ β n u s z = 0 ↔
      ∀ τ < n, ∀ π : Policy U T, x.actionAt π τ = u →
        x.softPosteriorAt K hK ξ β n π = 0 ∨
        x.softSmoothedMassUpTo K ξ n π (τ + 1) z = 0 ∨
        x.softSmoothedMassUpTo K ξ n π τ s = 0) := by
  refine ⟨by rw [same]; exact ((c.b u s).law_zero z).mpr forbidden, ?_⟩
  unfold Trial.softTransitionCountUpTo
  have nonneg (τ : ℕ) (π : Policy U T) :
      0 ≤ if x.actionAt π τ = u then
        x.softPosteriorAt K hK ξ β n π *
          (x.softSmoothedMassUpTo K ξ n π (τ + 1) z * x.softSmoothedMassUpTo K ξ n π τ s)
      else 0 := by
    split
    · exact mul_nonneg (x.softPosteriorAt_nonneg K hK ξ β n π)
        (mul_nonneg (x.softSmoothedMassUpTo_nonneg K hK ξ n π (τ + 1) z)
          (x.softSmoothedMassUpTo_nonneg K hK ξ n π τ s))
    · exact le_rfl
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => Finset.sum_nonneg fun π _ => nonneg τ π)]
  simp only [Finset.mem_range, Finset.sum_eq_zero_iff_of_nonneg (fun π _ => nonneg _ π),
    Finset.mem_univ, true_implies, ite_eq_right_iff, mul_eq_zero]

variable [Nonempty S] [Nonempty O]

/-- Reading an old dense table changes none of its laws or novelty weights. -/
def dense (p : Concentrations S O U T) : Tables S O U where
  a s := ⟨Finset.univ, Finset.univ_nonempty, fun o => p.a.conc o s,
    fun o _ => p.a.pos o s, by simp⟩
  b u s := ⟨Finset.univ, Finset.univ_nonempty, p.b u s, fun z _ => p.b_pos u s z, by simp⟩
  d := ⟨Finset.univ, Finset.univ_nonempty, p.d, fun s _ => p.d_pos s, by simp⟩

omit [Fintype U] [DecidableEq U] in
theorem dense_trial (p : Concentrations S O U T) (hT : 0 < T) :
    (dense p).trial p.preference p.e β hT = p.trial β hT := by
  simp [trial, model, dense, Row.total, Row.novelty, Concentrations.trial,
    Concentrations.model]
  exact ⟨rfl,rfl,rfl⟩

include hη hℓ in
theorem dense_update (p : Concentrations S O U T) :
    (dense p).learnForgetting x η hη ρ K hK ξ ℓ hℓ β n =
      dense (p.learnForgetting ρ x η hη K hK ξ ℓ hℓ β n) := by
  simp [learnForgetting, Row.update, dense, Concentrations.learnForgetting,
    Concentrations.learnSoftUpTo, Concentrations.forget, DirichletLearning.accumulate_conc]
  refine ⟨funext fun s => Row.ext rfl (funext fun o => ?_),
    funext fun u => funext fun s => Row.ext rfl (funext fun z => ?_), funext fun s => ?_⟩ <;>
    simp [Row.cell, pairs, initialPriorLearning]

end Tables

/-- The rational counterpart of a row in QCounts or QTransitionsValid.
The law is supplied, so the checker can reject a wrong normalization. -/
structure QRow (I : Type*) where
  allowed : Finset I
  count : I → ℚ
  law : I → ℚ

namespace QRow

variable (q r : QRow I)

def valid : Prop :=
  q.allowed.Nonempty ∧
  ∀ i, (if i ∈ q.allowed then 0 < q.count i else q.count i = 0) ∧
    q.law i = q.count i / ∑ j, q.count j

instance : Decidable q.valid := by unfold valid; infer_instance

def toReal (h : q.valid) : Row I where
  allowed := q.allowed
  inhabited := h.1
  count i := q.count i
  pos i hi := by exact_mod_cast (show 0 < q.count i by simpa [hi] using (h.2 i).1)
  off i hi := by exact_mod_cast (show q.count i = 0 by simpa [hi] using (h.2 i).1)

theorem read (h : q.valid) (i : I) : (q.law i : ℝ) = (q.toReal h).law i := by
  rw [(h.2 i).2, Rat.cast_div, Rat.cast_sum]
  rfl

/-- An exact arithmetic check on the supplied increment. As in QLearn
the caller must separately tie the increment to the trial's readings. -/
def validStep (ω : ℚ) (inc : I → ℚ) : Prop :=
  q.valid ∧ r.valid ∧ q.allowed = r.allowed ∧ 0 < ω ∧ ω ≤ 1 ∧
  (∀ i, 0 ≤ inc i) ∧ ∀ i, r.count i = Row.cell q.allowed ω q.count inc i

instance (ω : ℚ) (inc : I → ℚ) : Decidable (q.validStep r ω inc) := by
  unfold validStep
  infer_instance

def check (ω : ℚ) (inc : I → ℚ) := decide (q.validStep r ω inc)

def rate (ω : ℚ) (pos : 0 < ω) (le : ω ≤ 1) : ForgetRate :=
  ⟨ω, by exact_mod_cast pos, by exact_mod_cast le⟩

theorem sound (ω : ℚ) (inc : I → ℚ) (ok : q.check r ω inc = true) :
    ∃ (h : q.valid) (k : r.valid) (w : ForgetRate) (nn : ∀ i, 0 ≤ (inc i : ℝ)),
      w.val = ω ∧ (q.toReal h).update w (fun i => (inc i : ℝ)) nn = r.toReal k ∧
      (∀ i, (q.law i : ℝ) = (q.toReal h).law i) ∧
      ∀ i, (r.law i : ℝ) = (r.toReal k).law i := by
  obtain ⟨h,k,m,pos,le,nn,step⟩ := of_decide_eq_true ok
  refine ⟨h,k,rate ω pos le,fun i => by exact_mod_cast nn i,rfl,?_,q.read h,r.read k⟩
  have eq : ((q.toReal h).update (rate ω pos le) (fun i => (inc i : ℝ))
      (fun i => by exact_mod_cast nn i)).count = (r.toReal k).count := by
    funext i
    change Row.cell q.allowed (ω : ℝ) (fun j => (q.count j : ℝ)) (fun j => (inc j : ℝ)) i =
      (r.count i : ℝ)
    rw [step i]
    by_cases hi : i ∈ q.allowed <;> simp [Row.cell, hi]
  exact Row.ext m eq

/-- The exact seam of carries: both sides validate their support and
the next starting counts are the preceding final counts. -/
def follows : Prop :=
  q.valid ∧ r.valid ∧ q.allowed = r.allowed ∧ ∀ i, q.count i = r.count i

instance : Decidable (q.follows r) := by unfold follows; infer_instance

theorem carry (h : q.follows r) : (q.toReal h.1) = (r.toReal h.2.1) :=
  Row.ext h.2.2.1 (funext fun i => congrArg (fun x : ℚ => (x : ℝ)) (h.2.2.2 i))

theorem refused (i : I) (hi : i ∉ r.allowed) (bad : r.count i ≠ 0) :
    ¬q.follows r := by
  intro h
  exact bad (by simpa [hi] using (h.2.1.2 i).1)

end QRow

namespace Example

open ExactBeliefTrajectory

/-- False is state 1, true state 2. A single move, with a neutral
observation on each side. The three legal paths have probabilities
1/2, 1/4 and 1/4. The fourth path has probability zero. -/
def first : Row Bool :=
  ⟨{false}, by simp, fun i => if i then 0 else 1, by simp, by simp⟩

def both : Row Bool :=
  ⟨Finset.univ, Finset.univ_nonempty, fun _ => 1, by simp, by simp⟩

def neutral : Row Unit :=
  ⟨Finset.univ, Finset.univ_nonempty, fun _ => 1, by simp, by simp⟩

def counts : Tables Bool Unit Unit :=
  ⟨fun _ => neutral, fun _ i => if i then both else first, both⟩

def x : Trial Bool Unit Unit 1 :=
  counts.trial (Preference.constant (fun _ => 1) (fun _ => zero_le_one))
    (Habit.uniform _) ⟨1,one_pos⟩ (by decide)

def obs : ℕ → Unit := fun _ => ()
def plan : Policy Unit 1 := fun _ => ()

theorem law :
    x.gen.model.B () false false = 1 ∧ x.gen.model.B () false true = 0 ∧
    x.gen.model.B () true false = 1/2 ∧ x.gen.model.B () true true = 1/2 ∧
    ∀ i, x.gen.model.q₀ i = 1/2 := by
  norm_num [x, Tables.trial, Tables.model, counts, first, both, Row.law, Row.total]

theorem reading (s : Bool) (t : ℕ) :
    Trial.streamLikelihood x.gen.model.A (pointStream obs) s t = 1 := by
  simp [Trial.streamLikelihood, softLikelihood, pointStream, obs, x, Tables.trial,
    Tables.model, counts, neutral, Row.law, Row.total]

theorem evidence (B : Bool → Bool → ℝ) (sum : ∀ s, ∑ z, B s z = 1) (q : Belief Bool) :
    observationProbability x.gen.model.A B () q.p = 1 := by
  have a (s : Bool) : x.gen.model.A s () = 1 := by
    simp [x, Tables.trial, Tables.model, counts, neutral, Row.law, Row.total]
  simp only [observationProbability, a, one_mul, predictedState]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum, one_mul, q.sum_one]

theorem live : x.beliefUnder obs plan 1 ≠ none := by
  have start : x.beliefUnder obs plan 0 ≠ none := by
    rw [Trial.beliefUnder, ne_eq, bayesUpdate_eq_none_iff]
    exact (evidence noTransition (fun s => by simp [noTransition]) _).trans_ne one_ne_zero
  rw [Trial.beliefUnder]
  cases h : x.beliefUnder obs plan 0 with
  | none => exact (start h).elim
  | some q =>
    rw [Option.bind_some, ne_eq, bayesUpdate_eq_none_iff]
    exact (evidence _ (x.gen.model.B_rowsum _) q).trans_ne one_ne_zero

theorem posterior :
    x.softPosteriorAt x.gen.model.A x.gen.model.A_nonneg (pointStream obs)
      x.betaPrior 1 plan = 1 := by
  have g : x.gFrom (x.beliefUnder obs) plan 1 = 0 := by
    unfold Trial.gFrom
    cases h : x.beliefUnder obs plan 1 with
    | none => exact (live h).elim
    | some s => simp
  have f : x.freeEnergy obs plan 1 ≠ ⊤ := mt (x.freeEnergy_eq_top_iff obs plan 1).mp live
  have b := x.freeEnergy_ne_bot obs plan 1
  unfold Trial.softPosteriorAt Trial.posteriorFrom extendedPolicyPosterior
  rw [show x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream obs) =
    x.beliefUnder obs from funext fun p => funext (x.softBeliefUnder_point obs p)]
  rw [show x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream obs) =
    x.freeEnergy obs from funext fun p => funext (x.softFreeEnergy_point obs p)]
  rw [Fintype.sum_eq_single plan (fun p h => (h (Subsingleton.elim p plan)).elim)]
  simp only [extendedPolicyWeight, g, mul_zero, neg_zero, zero_sub]
  rw [← EReal.coe_toReal f b, ← EReal.coe_neg, EReal.exp_coe]
  simp [x, Tables.trial, Habit.uniform, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    Real.exp_ne_zero]

def smooth := x.softSmoothedMassUpTo x.gen.model.A (pointStream obs) 1 plan

theorem marginals :
    smooth 0 false = 1/2 ∧ smooth 0 true = 1/2 ∧
    smooth 1 false = 3/4 ∧ smooth 1 true = 1/4 := by
  have move (t : ℕ) : x.actionAt plan t = () := Subsingleton.elim _ _
  obtain ⟨a,b,c,d,q⟩ := law
  norm_num [smooth, Trial.softSmoothedMassUpTo, Smoothing.smoothed, Smoothing.evidence,
    Smoothing.fwd, Smoothing.bwd, reading, move, a, b, c, d, q]

def raw := x.softTransitionCountUpTo x.gen.model.A x.gen.model.A_nonneg
  (pointStream obs) x.betaPrior 1 ()

theorem product :
    raw false false = 3/8 ∧ raw false true = 1/8 ∧
    raw true false = 3/8 ∧ raw true true = 1/8 := by
  have cell (s z : Bool) : raw s z = smooth 1 z * smooth 0 s := by
    unfold raw Trial.softTransitionCountUpTo
    simp only [Finset.range_one, Finset.sum_singleton]
    rw [Fintype.sum_eq_single plan (fun p h => (h (Subsingleton.elim p plan)).elim)]
    simp only [if_true, posterior, one_mul]
    rfl
  obtain ⟨a,b,c,d⟩ := marginals
  norm_num [cell, a, b, c, d]

/-- At unit rates the forbidden 1/8 disappears. Refusing instead
would leave the second row at (1,1), losing even its 3/8 and 1/8. -/
def next := counts.learnForgetting x 1 (by norm_num) ForgetRates.one
  x.gen.model.A x.gen.model.A_nonneg (pointStream obs) (pointStream obs)
  (pointStream_nonneg obs) x.betaPrior 1

theorem first_run :
    (next.b () false).count false = 11/8 ∧ (next.b () false).count true = 0 ∧
    (next.b () true).count false = 11/8 ∧ (next.b () true).count true = 9/8 ∧
    (next.b () true).law false = 11/20 ∧ (next.b () true).law true = 9/20 ∧
    (counts.b () false).dropped (raw false) = 1/8 := by
  obtain ⟨a,b,c,d⟩ := product
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ first.dropped (raw false) = _
  have f (i j : Bool) : (next.b () i).count j =
      Row.cell (counts.b () i).allowed 1 (counts.b () i).count (raw i) j := by
    simp [next, Tables.learnForgetting, Row.update, ForgetRates.one, ForgetRate.one, raw]
  norm_num [Row.law, Row.total, f, Row.cell, counts, first, both, Row.dropped, a,b,c,d]
  rw [show ({false} : Finset Bool)ᶜ = {true} by decide]
  simpa using b

theorem refusal :
    ¬ (∀ i j, j ∉ (counts.b () i).allowed → raw i j = 0) ∧
    (counts.b () true).law false = 1/2 ∧ (counts.b () true).law true = 1/2 := by
  refine ⟨fun h => ?_,law.2.2.1,law.2.2.2.1⟩
  have bad := h false true (by simp [counts, first])
  rw [product.2.1] at bad
  norm_num at bad

/-- Exact row checks on three successive runs. The first uses the
product above. The second observes 2 → 2, the third observes 2 → 1,
with both endpoints known. -/
def one (a : ℚ) : QRow Bool :=
  ⟨{false}, fun i => if i then 0 else a, fun i => if i then 0 else 1⟩

def two (a b : ℚ) : QRow Bool :=
  ⟨Finset.univ, fun i => if i then b else a,
    fun i => if i then b / (a + b) else a / (a + b)⟩

def before : Bool → QRow Bool := fun i => if i then two 1 1 else one 1
def after1 : Bool → QRow Bool := fun i => if i then two (11/8) (9/8) else one (11/8)
def after2 : Bool → QRow Bool := fun i => if i then two (11/8) (17/8) else one (11/8)
def after3 : Bool → QRow Bool := fun i => if i then two (19/8) (17/8) else one (11/8)

def increments (_i j : Bool) : ℚ := if j then 1/8 else 3/8

theorem three_runs :
    (∀ i, (before i).check (after1 i) 1 (increments i) = true) ∧
    (∀ i, (after1 i).check (after2 i) 1 (fun j => if i && j then 1 else 0) = true) ∧
    (∀ i, (after2 i).check (after3 i) 1 (fun j => if i && !j then 1 else 0) = true) := by
  decide +kernel

/-- The rational first run uses precisely the statistic and counts
of the real trial above. -/
theorem first_exact (i j : Bool) :
    (increments i j : ℝ) = raw i j ∧
    ((before i).count j : ℝ) = (counts.b () i).count j ∧
    ((after1 i).count j : ℝ) = (next.b () i).count j := by
  obtain ⟨a,b,c,d⟩ := product
  obtain ⟨e,f,g,h,_⟩ := first_run
  cases i <;> cases j <;> norm_num [increments, before, after1, one, two, counts, first, both,
    a,b,c,d,e,f,g,h]

theorem laws :
    (after1 true).law false = 11/20 ∧ (after1 true).law true = 9/20 ∧
    (after2 true).law false = 11/28 ∧ (after2 true).law true = 17/28 ∧
    (after3 true).law false = 19/36 ∧ (after3 true).law true = 17/36 ∧
    (after3 false).law false = 1 ∧ (after3 false).law true = 0 := by
  decide +kernel

theorem seams :
    (∀ i, (after1 i).follows (after1 i)) ∧ (∀ i, (after2 i).follows (after2 i)) ∧
    ¬(after1 false).follows (two (11/8) 1) ∧
    ¬(after1 false).follows {one (11/8) with count := fun _ => 11/8} := by
  decide +kernel

/-- Only the typed state can give a verdict. The two verdicts are
possible there. A negative judgment on a usable statement can be wrong. -/
def reviewer (a b : ℚ) : QRow (Option Bool) :=
  ⟨{some false, some true}, fun j => j.elim 0 fun v => if v then b else a,
    fun j => j.elim 0 fun v => if v then b/(a+b) else a/(a+b)⟩

def untyped (a : ℚ) : QRow (Option Bool) :=
  ⟨{none}, fun j => if j = none then a else 0, fun j => if j = none then 1 else 0⟩

theorem review :
    (reviewer 1 3).check (reviewer 2 3) 1 (fun j => if j = some false then 1 else 0) = true ∧
    (untyped 1).check (untyped 2) 1 (fun j => if j = none then 1 else 0) = true ∧
    (reviewer 2 3).law (some false) = 2/5 ∧ (reviewer 2 3).law (some true) = 3/5 ∧
    (reviewer 2 3).law none = 0 ∧ (untyped 2).law none = 1 ∧
    (untyped 2).law (some false) = 0 ∧ (untyped 2).law (some true) = 0 := by
  decide +kernel

end Example
end
end DarkTower.AIF.SupportLearning
