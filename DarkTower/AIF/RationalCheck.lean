import DarkTower.AIF.StepRecord

/-!
# A check of a step record over the rationals

Diagram queue DQ11 (`futon2 wm-defproject.clj`); plan read by claude-11
(whistles r37 D4, r38, 2026-12-14). `StepRecord.Valid` is a relation on real
numbers and mentions logarithms and exponentials, so it cannot be run. This
module gives a check that can: a record over the rationals, a Boolean
computed by rational arithmetic alone, and a proof of what a `true` implies.

* `expLo`, `expHi`: rational bounds on the exponential, `(1 + x/n)^n` below
  (for `−n ≤ x`) and `1/(1 − x/n)^n` above (for `x < n`);
  `expLo_le_exp`, `exp_le_expHi`.
* `LogCert n δ l v`: **a stored logarithm certified by rational arithmetic**:
  `expHi (l − δ) ≤ v ≤ expLo (l + δ)`, with the two side conditions. It gives
  `e^(l−δ) ≤ v ≤ e^(l+δ)` (`LogCert.bounds`), which is the form the record's
  clauses use, and `|ln v − l| ≤ δ` (`LogCert.abs_log_sub_le`).
* `QStepRecord`: the record of a step with every number a rational, and one
  more field, the stored logarithm of each policy's habit. `toReal` reads it
  as a `StepRecord`.
* `QModel`, `QPreference`, `QBelief`, `QGSum`, `QPosterior`, `QAction`,
  `QHanded`: the clauses over the rationals, each decidable, each with a
  soundness theorem into the real clause (`.sound`). The stored logarithms of
  the evidence, the posterior and the prior are cast as they are and
  certified by `LogCert`; the logarithm of the habit, which the real clause
  takes itself, is replaced by the stored one, certified.
* `QValid δ n`, `check δ n := decide (QValid δ n)`: **the check.**
* `check_sound`: **a record that passes the check at tolerance `δ` is valid
  at `3δ`, but for the rollout of the terms of `G`**
  (`StepRecord.ValidButRollout`). The factor 3 is the two stored logarithms
  of the habit and the check's own tolerance in the log-odds; every other
  clause holds at `δ`.
* `StepRecord.ValidButRollout.valid`, `StepRecord.Valid.butRollout`: with the
  three rollout clauses it is `Valid`, and `Valid` implies it.
* `QSmallest`: the check run on a smallest record, which it passes
  (`check_step`), and on the same record with a wrong posterior, which it
  refuses (`check_wrong`). Both are theorems, proved by the kernel reducing
  the check (`decide +kernel`); `native_decide` is not used.

## Declared

* **The three rollout clauses are not checked in this module.** That the
  recorded risk, ambiguity and novelty are the ones rolled out from the
  recorded belief through the model (`GValid.risk_eq`, `ambiguity_eq`,
  `novelty_eq`) needs the logarithms of the predicted outcomes and of the
  likelihood to be stored and certified as well. `RationalCheckRollout` does
  that (`check2`, `check2_sound`: passing gives `StepRecord.Valid`). A record
  that passes only this module's `check` can carry terms of `G` that sum to
  its `G` and are not the rollout (`RationalCheckRollout.QSmallest`
  has one).
* For a record of real size the kernel may be too slow to reduce the check;
  then the check is run by evaluation (`#eval`, `#guard`), which is not a
  proof. What is always a theorem is the implication `check = true → …`.
* The check is for a step that observed an outcome (`StepRecord.Valid`). The
  record of a trial, a stop, a step with nothing received, two levels and the
  per-kind tables (`RunRecord`) have no rational check yet.
* The bounds on the exponential are loose for small `n`; `n` is a parameter
  of the check, and a larger `n` accepts a smaller `δ`.
-/

namespace DarkTower.AIF

open scoped BigOperators

/-! ## Rational bounds on the exponential -/

/-- A rational lower bound on `exp x`: `(1 + x/n)^n`, for `−n ≤ x`. -/
def expLo (n : ℕ) (x : ℚ) : ℚ := (1 + x / n) ^ n

/-- A rational upper bound on `exp x`: `1 / (1 − x/n)^n`, for `x < n`. -/
def expHi (n : ℕ) (x : ℚ) : ℚ := 1 / (1 - x / n) ^ n

theorem expLo_le_exp {n : ℕ} (hn : 0 < n) (x : ℚ) (hx : -(n : ℚ) ≤ x) :
    ((expLo n x : ℚ) : ℝ) ≤ Real.exp x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx' : -(n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hy : 0 ≤ 1 + (x : ℝ) / n := by
    have : -1 ≤ (x : ℝ) / n := by rw [le_div_iff₀ hn']; linarith
    linarith
  have h1 : 1 + (x : ℝ) / n ≤ Real.exp ((x : ℝ) / n) := by
    have := Real.add_one_le_exp ((x : ℝ) / n); linarith
  have h2 : (1 + (x : ℝ) / n) ^ n ≤ Real.exp ((x : ℝ) / n) ^ n := pow_le_pow_left₀ hy h1 n
  have h3 : Real.exp ((x : ℝ) / n) ^ n = Real.exp x := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  unfold expLo
  push_cast
  linarith

theorem exp_le_expHi {n : ℕ} (hn : 0 < n) (x : ℚ) (hx : x < n) :
    Real.exp x ≤ ((expHi n x : ℚ) : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hx' : (x : ℝ) < n := by exact_mod_cast hx
  have hy : 0 < 1 - (x : ℝ) / n := by
    have : (x : ℝ) / n < 1 := by rw [div_lt_one hn']; exact hx'
    linarith
  have h1 : 1 - (x : ℝ) / n ≤ Real.exp (-((x : ℝ) / n)) := by
    have := Real.add_one_le_exp (-((x : ℝ) / n)); linarith
  have h2 : Real.exp ((x : ℝ) / n) ≤ 1 / (1 - (x : ℝ) / n) := by
    rw [le_div_iff₀ hy]
    have : Real.exp ((x : ℝ) / n) * Real.exp (-((x : ℝ) / n)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos ((x : ℝ) / n)]
  have h3 : Real.exp ((x : ℝ) / n) ^ n ≤ (1 / (1 - (x : ℝ) / n)) ^ n :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 n
  have h4 : Real.exp ((x : ℝ) / n) ^ n = Real.exp x := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  unfold expHi
  push_cast
  rw [← h4]
  calc Real.exp ((x : ℝ) / n) ^ n ≤ (1 / (1 - (x : ℝ) / n)) ^ n := h3
    _ = 1 / (1 - (x : ℝ) / n) ^ n := by rw [one_div, inv_pow, one_div]

/-- **A stored logarithm is certified by rational arithmetic**: `l` is the
logarithm of `v` to within `δ`, in the form the record's clauses use. -/
def LogCert (n : ℕ) (δ l v : ℚ) : Prop :=
  0 < n ∧ -(n : ℚ) ≤ l + δ ∧ l - δ < n ∧ expHi n (l - δ) ≤ v ∧ v ≤ expLo n (l + δ)

instance (n : ℕ) (δ l v : ℚ) : Decidable (LogCert n δ l v) := by
  unfold LogCert; infer_instance

theorem LogCert.bounds {n : ℕ} {δ l v : ℚ} (h : LogCert n δ l v) :
    Real.exp ((l : ℝ) - δ) ≤ v ∧ (v : ℝ) ≤ Real.exp ((l : ℝ) + δ) := by
  obtain ⟨hn, h1, h2, h3, h4⟩ := h
  constructor
  · have := exp_le_expHi hn (l - δ) h2
    have h3' : ((expHi n (l - δ) : ℚ) : ℝ) ≤ v := by exact_mod_cast h3
    push_cast at this
    linarith
  · have := expLo_le_exp hn (l + δ) h1
    have h4' : (v : ℝ) ≤ ((expLo n (l + δ) : ℚ) : ℝ) := by exact_mod_cast h4
    push_cast at this
    linarith

theorem LogCert.pos {n : ℕ} {δ l v : ℚ} (h : LogCert n δ l v) : (0 : ℝ) < v :=
  lt_of_lt_of_le (Real.exp_pos _) h.bounds.1

/-- A certified logarithm is within `δ` of the logarithm. -/
theorem LogCert.abs_log_sub_le {n : ℕ} {δ l v : ℚ} (h : LogCert n δ l v) :
    |Real.log v - l| ≤ δ := by
  obtain ⟨h1, h2⟩ := h.bounds
  have hpos := h.pos
  have e1 : (l : ℝ) - δ ≤ Real.log v := by
    rw [← Real.log_exp ((l : ℝ) - δ)]; exact Real.log_le_log (Real.exp_pos _) h1
  have e2 : Real.log v ≤ (l : ℝ) + δ := by
    rw [← Real.log_exp ((l : ℝ) + δ)]; exact Real.log_le_log hpos h2
  rw [abs_le]; constructor <;> linarith

/-! ## The record over the rationals -/

/-- A rational read as a real. -/
def castQ (q : ℚ) : ℝ := (q : ℝ)

/-- A rational vector read as a real one. -/
def castV {n : ℕ} (v : Fin n → ℚ) : Fin n → ℝ := fun i => (v i : ℝ)

/-- **The record of one step, over the rationals.** As `StepRecord`, with
every number a rational, and one more field: the stored logarithm of each
policy's habit. -/
structure QStepRecord (nP nS nO nU H : ℕ) where
  step : Fin (H + 1)
  A : Fin nS → Fin nO → ℚ
  B : Fin nU → Fin nS → Fin nS → ℚ
  D : Fin nS → ℚ
  W : Fin nO → Fin nS → ℚ
  C : Fin (H + 1) → Fin nO → ℚ
  E : Fin nP → Recorded ℚ
  /-- The stored logarithm of the habit; read only where the habit is positive. -/
  logE : Fin nP → ℚ
  beta0 : ℚ
  policy : Fin nP → Fin H → Fin nU
  obs : Fin nO
  priorUnder : Fin nP → Option (Fin nS → ℚ)
  FBefore : Fin nP → Option ℚ
  logEvidence : Fin nP → Option ℚ
  belief : Fin nP → Option (Fin nS → ℚ)
  F : Fin nP → Recorded (Option ℚ)
  risk : Fin nP → Recorded ℚ
  ambiguity : Fin nP → Recorded ℚ
  novelty : Fin nP → Recorded ℚ
  G : Fin nP → ℚ
  logPosterior : Fin nP → Option ℚ
  posterior : Fin nP → ℚ
  logPrior : Fin nP → Option ℚ
  policyPrior : Fin nP → ℚ
  beta : ℚ
  stateEstimate : Fin nS → ℚ
  action : Option (Fin nU)
  handedDown : Option (Fin nO → ℚ)
  handedFirst : Option (Fin nO → ℚ)

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (r : QStepRecord nP nS nO nU H)

/-- The record read over the reals. -/
def toReal : StepRecord nP nS nO nU H where
  step := r.step
  A := fun s o => r.A s o
  B := fun u s s' => r.B u s s'
  D := fun s => r.D s
  W := fun o s => r.W o s
  C := fun τ o => r.C τ o
  E := fun p => ⟨(r.E p).value, (r.E p).status⟩
  beta0 := r.beta0
  policy := r.policy
  obs := r.obs
  priorUnder := fun p => (r.priorUnder p).map castV
  FBefore := fun p => (r.FBefore p).map castQ
  logEvidence := fun p => (r.logEvidence p).map castQ
  belief := fun p => (r.belief p).map castV
  F := fun p => ⟨((r.F p).value).map castQ, (r.F p).status⟩
  risk := fun p => ⟨(r.risk p).value, (r.risk p).status⟩
  ambiguity := fun p => ⟨(r.ambiguity p).value, (r.ambiguity p).status⟩
  novelty := fun p => ⟨(r.novelty p).value, (r.novelty p).status⟩
  G := fun p => r.G p
  logPosterior := fun p => (r.logPosterior p).map castQ
  posterior := fun p => r.posterior p
  logPrior := fun p => (r.logPrior p).map castQ
  policyPrior := fun p => r.policyPrior p
  beta := r.beta
  stateEstimate := fun s => r.stateEstimate s
  action := r.action
  handedDown := (r.handedDown).map castV
  handedFirst := (r.handedFirst).map castV

/-- A rational vector is a distribution within `δ`. -/
def QDist {n : ℕ} (δ : ℚ) (v : Fin n → ℚ) : Prop := (∀ i, 0 ≤ v i) ∧ |∑ i, v i - 1| ≤ δ

instance {n : ℕ} (δ : ℚ) (v : Fin n → ℚ) : Decidable (QDist δ v) := by
  unfold QDist; infer_instance

theorem QDist.isDist {n : ℕ} {δ : ℚ} {v : Fin n → ℚ} (h : QDist δ v) :
    IsDist (δ : ℝ) (castV v) := by
  refine ⟨fun i => by simp only [castV]; exact_mod_cast h.1 i, ?_⟩
  have := h.2
  simp only [castV]
  exact_mod_cast this

/-! ### The model and the preferences -/

def QModel (δ : ℚ) : Prop :=
  (∀ s, QDist δ (r.A s)) ∧ (∀ u s, QDist δ (r.B u s)) ∧ QDist δ r.D ∧ ∀ o s, 0 ≤ r.W o s

instance (δ : ℚ) : Decidable (r.QModel δ) := by unfold QModel; infer_instance

theorem QModel.sound {δ : ℚ} (h : r.QModel δ) : r.toReal.ModelValid δ :=
  ⟨fun s => (h.1 s).isDist, fun u s => (h.2.1 u s).isDist, h.2.2.1.isDist,
    fun o s => by show (0 : ℝ) ≤ (r.W o s : ℝ); exact_mod_cast h.2.2.2 o s⟩

def QPreference (δ : ℚ) : Prop := ∀ τ, QDist δ (r.C τ) ∧ ∀ o, 0 < r.C τ o

instance (δ : ℚ) : Decidable (r.QPreference δ) := by unfold QPreference; infer_instance

theorem QPreference.sound {δ : ℚ} (h : r.QPreference δ) : r.toReal.PreferenceValid δ :=
  fun τ => ⟨(h τ).1.isDist, fun o => by
    show (0 : ℝ) < (r.C τ o : ℝ); exact_mod_cast (h τ).2 o⟩

/-! ### Belief and F -/

/-- The evidence a prior gives the observation, over the rationals. -/
def qev (pr : Fin nS → ℚ) : ℚ := ∑ s, r.A s r.obs * pr s

theorem evidence_cast (pr : Fin nS → ℚ) : r.toReal.evidence (castV pr) = (r.qev pr : ℝ) := by
  simp only [StepRecord.evidence, toReal, qev, castV]
  push_cast
  rfl

theorem map_castV_eq_some {n : ℕ} {o : Option (Fin n → ℚ)} {v : Fin n → ℝ}
    (h : o.map castV = some v) : ∃ v', o = some v' ∧ v = castV v' := by
  obtain ⟨v', h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨v', h1, h2.symm⟩

theorem map_cast_eq_some {o : Option ℚ} {v : ℝ}
    (h : o.map castQ = some v) : ∃ v' : ℚ, o = some v' ∧ v = (v' : ℝ) := by
  obtain ⟨v', h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨v', h1, h2.symm⟩

/-- The belief clauses, over the rationals. The stored logarithm of the
evidence is certified by `LogCert`. -/
def QBelief (δ : ℚ) (n : ℕ) : Prop :=
  (r.step.val = 0 → ∀ p, r.priorUnder p = some r.D ∧ r.FBefore p = some 0) ∧
  (∀ p, (r.priorUnder p).isSome = (r.FBefore p).isSome) ∧
  (∀ p, ∀ pr ∈ r.priorUnder p, QDist δ pr) ∧
  (∀ p, (r.belief p).isSome = true ↔ ∃ pr ∈ r.priorUnder p, 0 < r.qev pr) ∧
  (∀ p, ∀ b ∈ r.belief p, QDist δ b) ∧
  (∀ p, ∀ pr ∈ r.priorUnder p, ∀ b ∈ r.belief p, ∀ s,
    |b s - r.A s r.obs * pr s / r.qev pr| ≤ δ) ∧
  (∀ p, ∀ pr ∈ r.priorUnder p, ∀ b ∈ r.belief p, ∀ s,
    b s = 0 ↔ r.A s r.obs * pr s = 0) ∧
  (∀ p, ((r.F p).value).isSome = (r.belief p).isSome) ∧
  (∀ p, (r.logEvidence p).isSome = (r.belief p).isSome) ∧
  (∀ p, ∀ pr ∈ r.priorUnder p, ∀ l ∈ r.logEvidence p, LogCert n δ l (r.qev pr)) ∧
  (∀ p, ∀ f ∈ (r.F p).value, ∀ fb ∈ r.FBefore p, ∀ l ∈ r.logEvidence p,
    |f - (fb - l)| ≤ δ)

instance (δ : ℚ) (n : ℕ) : Decidable (r.QBelief δ n) := by unfold QBelief; infer_instance

theorem QBelief.sound {δ : ℚ} {n : ℕ} (h : r.QBelief δ n) {ε : ℝ} (hε : (δ : ℝ) ≤ ε) :
    r.toReal.BeliefValid ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine
    { first := ?_, prior_iff := ?_, prior_dist := ?_, belief_iff := ?_, belief_dist := ?_,
      bayes := ?_, zero_iff := ?_, F_iff := ?_, logEvidence_iff := ?_, logEvidence_eq := ?_,
      F_eq := ?_ }
  · intro h0 p
    obtain ⟨a, b⟩ := h1 h0 p
    constructor
    · show (r.priorUnder p).map castV = some (fun s => (r.D s : ℝ))
      rw [a]; rfl
    · show (r.FBefore p).map castQ = some 0
      rw [b]; simp [castQ]
  · intro p
    show ((r.priorUnder p).map castV).isSome ↔
      ((r.FBefore p).map castQ).isSome
    rw [Option.isSome_map, Option.isSome_map, h2 p]
  · intro p pr hpr
    obtain ⟨pr', hp', rfl⟩ := map_castV_eq_some hpr
    exact (h3 p pr' hp').isDist.mono hε
  · intro p
    show ((r.belief p).map castV).isSome ↔
      ∃ pr, (r.priorUnder p).map castV = some pr ∧ 0 < r.toReal.evidence pr
    rw [Option.isSome_map]
    constructor
    · intro hb
      obtain ⟨pr', hp', hpos⟩ := (h4 p).mp hb
      refine ⟨castV pr', by rw [Option.mem_def.mp hp']; rfl, ?_⟩
      rw [evidence_cast]; exact_mod_cast hpos
    · rintro ⟨pr, hpr, hpos⟩
      obtain ⟨pr', hp', rfl⟩ := map_castV_eq_some hpr
      rw [evidence_cast] at hpos
      exact (h4 p).mpr ⟨pr', hp', by exact_mod_cast hpos⟩
  · intro p b hb
    obtain ⟨b', hb', rfl⟩ := map_castV_eq_some hb
    exact (h5 p b' hb').isDist.mono hε
  · intro p pr b hpr hb s
    obtain ⟨pr', hp', rfl⟩ := map_castV_eq_some hpr
    obtain ⟨b', hb', rfl⟩ := map_castV_eq_some hb
    rw [evidence_cast]
    have := h6 p pr' hp' b' hb' s
    have hc : |((b' s : ℚ) : ℝ) - (r.A s r.obs : ℝ) * (pr' s : ℝ) / (r.qev pr' : ℝ)| ≤ (δ : ℝ) := by
      exact_mod_cast this
    exact hc.trans hε
  · intro p pr b hpr hb s
    obtain ⟨pr', hp', rfl⟩ := map_castV_eq_some hpr
    obtain ⟨b', hb', rfl⟩ := map_castV_eq_some hb
    have := h7 p pr' hp' b' hb' s
    show ((b' s : ℚ) : ℝ) = 0 ↔ (r.A s r.obs : ℝ) * (pr' s : ℝ) = 0
    exact_mod_cast this
  · intro p
    show (((r.F p).value).map castQ).isSome ↔ ((r.belief p).map castV).isSome
    rw [Option.isSome_map, Option.isSome_map, h8 p]
  · intro p
    show ((r.logEvidence p).map castQ).isSome ↔
      ((r.belief p).map castV).isSome
    rw [Option.isSome_map, Option.isSome_map, h9 p]
  · intro p pr l hpr hl
    obtain ⟨pr', hp', rfl⟩ := map_castV_eq_some hpr
    obtain ⟨l', hl', rfl⟩ := map_cast_eq_some hl
    obtain ⟨b1, b2⟩ := (h10 p pr' hp' l' hl').bounds
    rw [evidence_cast]
    exact ⟨(Real.exp_le_exp.mpr (by linarith)).trans b1,
      b2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  · intro p f fb l hf hfb hl
    obtain ⟨f', hf', rfl⟩ := map_cast_eq_some hf
    obtain ⟨fb', hfb', rfl⟩ := map_cast_eq_some hfb
    obtain ⟨l', hl', rfl⟩ := map_cast_eq_some hl
    have := h11 p f' hf' fb' hfb' l' hl'
    have hc : |((f' : ℚ) : ℝ) - ((fb' : ℝ) - (l' : ℝ))| ≤ (δ : ℝ) := by exact_mod_cast this
    exact hc.trans hε

/-! ### The sum of the terms of G -/

/-- Whether a status claims the term is identically zero. -/
def isReducedZero : QuantityStatus → Bool
  | .reducedIdenticallyZero _ => true
  | _ => false

end QStepRecord

/-- The part of `GValid` that is arithmetic on recorded values: `G` is the
combination of its recorded terms, and a term claimed identically zero is
zero. The three clauses that tie the terms to the rollout are apart. -/
structure StepRecord.GSumValid {nP nS nO nU H : ℕ} (r : StepRecord nP nS nO nU H) (ε : ℝ) :
    Prop where
  sum_eq : ∀ p, (r.belief p).isSome →
    |r.G p - ((r.risk p).value + (r.ambiguity p).value - (r.novelty p).value)| ≤ ε * r.beta
  novelty_zero : ∀ p red, (r.novelty p).status = .reducedIdenticallyZero red →
    (r.novelty p).value = 0
  ambiguity_zero : ∀ p red, (r.ambiguity p).status = .reducedIdenticallyZero red →
    (r.ambiguity p).value = 0

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (r : QStepRecord nP nS nO nU H)

def QGSum (δ : ℚ) : Prop :=
  (∀ p, (r.belief p).isSome = true →
    |r.G p - ((r.risk p).value + (r.ambiguity p).value - (r.novelty p).value)| ≤ δ * r.beta) ∧
  (∀ p, isReducedZero (r.novelty p).status = true → (r.novelty p).value = 0) ∧
  (∀ p, isReducedZero (r.ambiguity p).status = true → (r.ambiguity p).value = 0)

instance (δ : ℚ) : Decidable (r.QGSum δ) := by unfold QGSum; infer_instance

theorem QGSum.sound {δ : ℚ} (h : r.QGSum δ) (hβ : 0 < r.beta) {ε : ℝ} (hε : (δ : ℝ) ≤ ε) :
    r.toReal.GSumValid ε where
  sum_eq := fun p hb => by
    have hb' : ((r.belief p).map castV).isSome = true := hb
    rw [Option.isSome_map] at hb'
    have := h.1 p hb'
    have hc : |(r.G p : ℝ) - (((r.risk p).value : ℝ) + ((r.ambiguity p).value : ℝ) -
        ((r.novelty p).value : ℝ))| ≤ (δ : ℝ) * (r.beta : ℝ) := by exact_mod_cast this
    have hβ' : (0 : ℝ) < (r.beta : ℝ) := by exact_mod_cast hβ
    exact hc.trans (mul_le_mul_of_nonneg_right hε hβ'.le)
  novelty_zero := fun p red hs => by
    have hs' : (r.novelty p).status = .reducedIdenticallyZero red := hs
    have := h.2.1 p (by rw [hs']; rfl)
    show (((r.novelty p).value : ℚ) : ℝ) = 0
    rw [this]; simp
  ambiguity_zero := fun p red hs => by
    have hs' : (r.ambiguity p).status = .reducedIdenticallyZero red := hs
    have := h.2.2 p (by rw [hs']; rfl)
    show (((r.ambiguity p).value : ℚ) : ℝ) = 0
    rw [this]; simp

/-! ### Posterior and temperature -/

/-- The score with the stored logarithm of the habit. -/
def qscore (p : Fin nP) (f : ℚ) : ℚ := r.logE p - f - r.G p / r.beta

def QPosterior (δ : ℚ) (n : ℕ) : Prop :=
  0 < r.beta0 ∧ 0 < r.beta ∧ (∀ p, 0 ≤ (r.E p).value) ∧
  QDist δ r.posterior ∧ QDist δ r.policyPrior ∧
  (∀ p, 0 < (r.E p).value → LogCert n δ (r.logE p) (r.E p).value) ∧
  (∀ p, (r.logPosterior p).isSome = true ↔
    (((r.F p).value).isSome = true ∧ 0 < (r.E p).value)) ∧
  (∀ p, (r.logPrior p).isSome = true ↔
    (((r.F p).value).isSome = true ∧ 0 < (r.E p).value)) ∧
  (∀ p, r.logPosterior p = none → r.posterior p = 0) ∧
  (∀ p, r.logPrior p = none → r.policyPrior p = 0) ∧
  (∀ p, ∀ l ∈ r.logPosterior p, LogCert n δ l (r.posterior p)) ∧
  (∀ p, ∀ l ∈ r.logPrior p, LogCert n δ l (r.policyPrior p)) ∧
  (∀ p q, ∀ lp ∈ r.logPosterior p, ∀ lq ∈ r.logPosterior q, ∀ fp ∈ (r.F p).value,
    ∀ fq ∈ (r.F q).value, |(lp - lq) - (r.qscore p fp - r.qscore q fq)| ≤ δ) ∧
  (∀ p q, ∀ lp ∈ r.logPrior p, ∀ lq ∈ r.logPrior q,
    |(lp - lq) - (r.qscore p 0 - r.qscore q 0)| ≤ δ) ∧
  |r.beta0 - r.beta + ∑ p, (r.posterior p - r.policyPrior p) * r.G p| ≤ δ

instance (δ : ℚ) (n : ℕ) : Decidable (r.QPosterior δ n) := by
  unfold QPosterior; infer_instance

theorem live_iff (p : Fin nP) :
    r.toReal.Live p ↔ (((r.F p).value).isSome = true ∧ 0 < (r.E p).value) := by
  unfold StepRecord.Live
  show (((r.F p).value).map castQ).isSome = true ∧ (0 : ℝ) < ((r.E p).value : ℝ) ↔ _
  rw [Option.isSome_map]
  constructor
  · rintro ⟨a, b⟩; exact ⟨a, by exact_mod_cast b⟩
  · rintro ⟨a, b⟩; exact ⟨a, by exact_mod_cast b⟩

theorem QPosterior.sound {δ : ℚ} {n : ℕ} (h : r.QPosterior δ n) (hδ : 0 ≤ δ) {ε : ℝ}
    (hε : 3 * (δ : ℝ) ≤ ε) : r.toReal.PosteriorValid ε := by
  obtain ⟨h1, h2, h3, h4, h5, hE, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hδε : (δ : ℝ) ≤ ε := by linarith
  refine
    { beta0_pos := by show (0 : ℝ) < (r.beta0 : ℝ); exact_mod_cast h1
      beta_pos := by show (0 : ℝ) < (r.beta : ℝ); exact_mod_cast h2
      habit_nonneg := fun p => by show (0 : ℝ) ≤ ((r.E p).value : ℝ); exact_mod_cast h3 p
      posterior_dist := h4.isDist.mono hδε
      prior_dist := h5.isDist.mono hδε
      logPosterior_iff := ?_
      logPrior_iff := ?_
      posterior_none := ?_
      prior_none := ?_
      posterior_exp := ?_
      prior_exp := ?_
      posterior_odds := ?_
      prior_odds := ?_
      precision := ?_ }
  · intro p
    rw [live_iff]
    show ((r.logPosterior p).map castQ).isSome = true ↔ _
    rw [Option.isSome_map]; exact h6 p
  · intro p
    rw [live_iff]
    show ((r.logPrior p).map castQ).isSome = true ↔ _
    rw [Option.isSome_map]; exact h7 p
  · intro p hn
    have hn' : (r.logPosterior p).map castQ = none := hn
    rw [Option.map_eq_none_iff] at hn'
    show ((r.posterior p : ℚ) : ℝ) = 0
    rw [h8 p hn']; simp
  · intro p hn
    have hn' : (r.logPrior p).map castQ = none := hn
    rw [Option.map_eq_none_iff] at hn'
    show ((r.policyPrior p : ℚ) : ℝ) = 0
    rw [h9 p hn']; simp
  · intro p l hl
    obtain ⟨l', hl', rfl⟩ := map_cast_eq_some hl
    obtain ⟨b1, b2⟩ := (h10 p l' hl').bounds
    exact ⟨(Real.exp_le_exp.mpr (by linarith)).trans b1,
      b2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  · intro p l hl
    obtain ⟨l', hl', rfl⟩ := map_cast_eq_some hl
    obtain ⟨b1, b2⟩ := (h11 p l' hl').bounds
    exact ⟨(Real.exp_le_exp.mpr (by linarith)).trans b1,
      b2.trans (Real.exp_le_exp.mpr (by linarith))⟩
  · intro p q lp lq fp fq hlp hlq hfp hfq
    obtain ⟨lp', hlp', rfl⟩ := map_cast_eq_some hlp
    obtain ⟨lq', hlq', rfl⟩ := map_cast_eq_some hlq
    obtain ⟨fp', hfp', rfl⟩ := map_cast_eq_some hfp
    obtain ⟨fq', hfq', rfl⟩ := map_cast_eq_some hfq
    have hEp : 0 < (r.E p).value := ((h6 p).mp (by rw [hlp']; rfl)).2
    have hEq : 0 < (r.E q).value := ((h6 q).mp (by rw [hlq']; rfl)).2
    have a := (hE p hEp).abs_log_sub_le
    have b := (hE q hEq).abs_log_sub_le
    have c := h12 p q lp' hlp' lq' hlq' fp' hfp' fq' hfq'
    unfold qscore at c
    have c' : |((lp' : ℝ) - lq') - (((r.logE p : ℝ) - fp' - (r.G p : ℝ) / (r.beta : ℝ)) -
        ((r.logE q : ℝ) - fq' - (r.G q : ℝ) / (r.beta : ℝ)))| ≤ (δ : ℝ) := by exact_mod_cast c
    show |((lp' : ℝ) - lq') -
      ((Real.log ((r.E p).value : ℝ) - (fp' : ℝ) - (r.G p : ℝ) / (r.beta : ℝ)) -
        (Real.log ((r.E q).value : ℝ) - (fq' : ℝ) - (r.G q : ℝ) / (r.beta : ℝ)))| ≤ ε
    rw [abs_le] at a b c' ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2, c'.1, c'.2]
  · intro p q lp lq hlp hlq
    obtain ⟨lp', hlp', rfl⟩ := map_cast_eq_some hlp
    obtain ⟨lq', hlq', rfl⟩ := map_cast_eq_some hlq
    have hEp : 0 < (r.E p).value := ((h7 p).mp (by rw [hlp']; rfl)).2
    have hEq : 0 < (r.E q).value := ((h7 q).mp (by rw [hlq']; rfl)).2
    have a := (hE p hEp).abs_log_sub_le
    have b := (hE q hEq).abs_log_sub_le
    have c := h13 p q lp' hlp' lq' hlq'
    unfold qscore at c
    have c' : |((lp' : ℝ) - lq') - (((r.logE p : ℝ) - 0 - (r.G p : ℝ) / (r.beta : ℝ)) -
        ((r.logE q : ℝ) - 0 - (r.G q : ℝ) / (r.beta : ℝ)))| ≤ (δ : ℝ) := by exact_mod_cast c
    show |((lp' : ℝ) - lq') -
      ((Real.log ((r.E p).value : ℝ) - 0 - (r.G p : ℝ) / (r.beta : ℝ)) -
        (Real.log ((r.E q).value : ℝ) - 0 - (r.G q : ℝ) / (r.beta : ℝ)))| ≤ ε
    rw [abs_le] at a b c' ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2, c'.1, c'.2]
  · have c' : |(r.beta0 : ℝ) - (r.beta : ℝ) +
        ∑ p, ((r.posterior p : ℝ) - (r.policyPrior p : ℝ)) * (r.G p : ℝ)| ≤ (δ : ℝ) := by
      exact_mod_cast h14
    exact c'.trans hδε

/-! ### Action and what is handed down -/

def qbeliefMass (p : Fin nP) (s : Fin nS) : ℚ :=
  match r.belief p with
  | some b => b s
  | none => 0

def qactionMass (h : r.step.val < H) (u : Fin nU) : ℚ :=
  ∑ p, if r.policy p ⟨r.step.val, h⟩ = u then r.posterior p else 0

def qpredictedNext (h : r.step.val < H) (s' : Fin nS) : ℚ :=
  ∑ p, r.posterior p * ∑ s, r.B (r.policy p ⟨r.step.val, h⟩) s s' * r.qbeliefMass p s

theorem beliefMass_cast (p : Fin nP) (s : Fin nS) :
    r.toReal.beliefMass p s = (r.qbeliefMass p s : ℝ) := by
  unfold StepRecord.beliefMass qbeliefMass
  show (match (r.belief p).map castV with
    | some b => b s
    | none => 0) = _
  cases r.belief p <;> simp [castV]

theorem actionMass_cast (h : r.step.val < H) (u : Fin nU) :
    r.toReal.actionMass h u = (r.qactionMass h u : ℝ) := by
  unfold StepRecord.actionMass qactionMass
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  show (if r.policy p ⟨r.step.val, h⟩ = u then (r.posterior p : ℝ) else 0) = _
  split_ifs <;> simp

theorem predictedNext_cast (h : r.step.val < H) (s' : Fin nS) :
    r.toReal.predictedNext h s' = (r.qpredictedNext h s' : ℝ) := by
  unfold StepRecord.predictedNext qpredictedNext
  simp only [beliefMass_cast]
  push_cast
  rfl

def QAction (δ : ℚ) : Prop :=
  (∀ s, |r.stateEstimate s - ∑ p, r.posterior p * r.qbeliefMass p s| ≤ δ) ∧
  ((r.action).isSome = true ↔ r.step.val < H) ∧
  (∀ h : r.step.val < H, ∀ a ∈ r.action, ∀ u, r.qactionMass h u ≤ r.qactionMass h a + δ)

instance (δ : ℚ) : Decidable (r.QAction δ) := by unfold QAction; infer_instance

theorem QAction.sound {δ : ℚ} (h : r.QAction δ) {ε : ℝ} (hε : (δ : ℝ) ≤ ε) :
    r.toReal.ActionValid ε where
  estimate := fun s => by
    simp only [beliefMass_cast]
    have c : |(r.stateEstimate s : ℝ) - ∑ p, (r.posterior p : ℝ) * (r.qbeliefMass p s : ℝ)| ≤
        (δ : ℝ) := by exact_mod_cast h.1 s
    exact c.trans hε
  action_iff := h.2.1
  most := fun hlt a ha u => by
    rw [actionMass_cast, actionMass_cast]
    have c : (r.qactionMass hlt u : ℝ) ≤ (r.qactionMass hlt a : ℝ) + (δ : ℝ) := by
      exact_mod_cast h.2.2 hlt a ha u
    linarith

def QHanded (δ : ℚ) : Prop :=
  ((r.handedDown).isSome = true ↔ r.step.val < H) ∧
  (∀ h : r.step.val < H, ∀ d ∈ r.handedDown, ∀ o,
    |d o - ∑ s', r.A s' o * r.qpredictedNext h s'| ≤ δ) ∧
  ((r.handedFirst).isSome = true ↔ r.step.val = 0) ∧
  (∀ d ∈ r.handedFirst, ∀ o, |d o - ∑ s, r.A s o * r.D s| ≤ δ)

instance (δ : ℚ) : Decidable (r.QHanded δ) := by unfold QHanded; infer_instance

theorem QHanded.sound {δ : ℚ} (h : r.QHanded δ) {ε : ℝ} (hε : (δ : ℝ) ≤ ε) :
    r.toReal.HandedDownValid ε where
  handed_iff := by
    show ((r.handedDown).map castV).isSome = true ↔ r.step.val < H
    rw [Option.isSome_map]; exact h.1
  handed_eq := fun hlt d hd o => by
    obtain ⟨d', hd', rfl⟩ := map_castV_eq_some hd
    simp only [predictedNext_cast]
    have c : |((d' o : ℚ) : ℝ) - ∑ s', (r.A s' o : ℝ) * (r.qpredictedNext hlt s' : ℝ)| ≤
        (δ : ℝ) := by exact_mod_cast h.2.1 hlt d' hd' o
    exact c.trans hε
  first_iff := by
    show ((r.handedFirst).map castV).isSome = true ↔ r.step.val = 0
    rw [Option.isSome_map]; exact h.2.2.1
  first_eq := fun d hd o => by
    obtain ⟨d', hd', rfl⟩ := map_castV_eq_some hd
    have c : |((d' o : ℚ) : ℝ) - ∑ s, (r.A s o : ℝ) * (r.D s : ℝ)| ≤ (δ : ℝ) := by
      exact_mod_cast h.2.2.2 d' hd' o
    exact c.trans hε

end QStepRecord

/-! ## The check, and what passing it implies -/

/-- **Everything `Valid` asks, except that the recorded terms of `G` are the
rollout.** -/
structure StepRecord.ValidButRollout {nP nS nO nU H : ℕ} (r : StepRecord nP nS nO nU H)
    (ε : ℝ) : Prop where
  model : r.ModelValid ε
  preference : r.PreferenceValid ε
  belief : r.BeliefValid ε
  gsum : r.GSumValid ε
  posterior : r.PosteriorValid ε
  action : r.ActionValid ε
  handedDown : r.HandedDownValid ε

/-- With the three rollout clauses, it is `Valid`. -/
theorem StepRecord.ValidButRollout.valid {nP nS nO nU H : ℕ} {r : StepRecord nP nS nO nU H}
    {ε : ℝ} (h : r.ValidButRollout ε)
    (hrisk : ∀ p b, r.belief p = some b → |(r.risk p).value - r.riskOf p b| ≤ ε * r.beta)
    (hamb : ∀ p b, r.belief p = some b →
      |(r.ambiguity p).value - r.ambiguityOf p b| ≤ ε * r.beta)
    (hnov : ∀ p b, r.belief p = some b →
      |(r.novelty p).value - r.noveltyOf p b| ≤ ε * r.beta) : r.Valid ε where
  model := h.model
  preference := h.preference
  belief := h.belief
  g := ⟨hrisk, hamb, hnov, h.gsum.sum_eq, h.gsum.novelty_zero, h.gsum.ambiguity_zero⟩
  posterior := h.posterior
  action := h.action
  handedDown := h.handedDown

/-- And a valid record passes it. -/
theorem StepRecord.Valid.butRollout {nP nS nO nU H : ℕ} {r : StepRecord nP nS nO nU H}
    {ε : ℝ} (h : r.Valid ε) : r.ValidButRollout ε where
  model := h.model
  preference := h.preference
  belief := h.belief
  gsum := ⟨h.g.sum_eq, h.g.novelty_zero, h.g.ambiguity_zero⟩
  posterior := h.posterior
  action := h.action
  handedDown := h.handedDown

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (r : QStepRecord nP nS nO nU H)

/-- **The rational clauses**, at tolerance `δ`, with `n` the number of
factors in the bounds on the exponential. -/
def QValid (δ : ℚ) (n : ℕ) : Prop :=
  0 ≤ δ ∧ r.QModel δ ∧ r.QPreference δ ∧ r.QBelief δ n ∧ r.QGSum δ ∧ r.QPosterior δ n ∧
    r.QAction δ ∧ r.QHanded δ

instance (δ : ℚ) (n : ℕ) : Decidable (r.QValid δ n) := by unfold QValid; infer_instance

/-- **The check**: a Boolean computed by rational arithmetic alone. -/
def check (δ : ℚ) (n : ℕ) : Bool := decide (r.QValid δ n)

/-- **A record that passes the check is valid at three times the check's
tolerance, but for the rollout of the terms of `G`.** -/
theorem check_sound {δ : ℚ} {n : ℕ} (h : r.check δ n = true) :
    r.toReal.ValidButRollout (3 * (δ : ℝ)) := by
  have hv : r.QValid δ n := of_decide_eq_true h
  obtain ⟨hδ, hm, hp, hb, hg, hpo, ha, hh⟩ := hv
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hle : (δ : ℝ) ≤ 3 * (δ : ℝ) := by linarith
  have hmod := QModel.sound r hm
  have hpref := QPreference.sound r hp
  exact
    { model := ⟨fun s => (hmod.1 s).mono hle, fun u s => (hmod.2.1 u s).mono hle,
        hmod.2.2.1.mono hle, hmod.2.2.2⟩
      preference := fun τ => ⟨(hpref τ).1.mono hle, (hpref τ).2⟩
      belief := QBelief.sound r hb hle
      gsum := QGSum.sound r hg hpo.2.1 hle
      posterior := QPosterior.sound r hpo hδ le_rfl
      action := QAction.sound r ha hle
      handedDown := QHanded.sound r hh hle }

end QStepRecord

/-! ## The check run on a smallest record -/

namespace QSmallest

/-- One state, one outcome, one policy, no action, over the rationals. -/
def step : QStepRecord 1 1 1 1 0 where
  step := 0
  A := fun _ _ => 1
  B := fun _ _ _ => 1
  D := fun _ => 1
  W := fun _ _ => 0
  C := fun _ _ => 1
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ k => k.elim0
  obs := 0
  priorUnder := fun _ => some fun _ => 1
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some fun _ => 1
  F := fun _ => ⟨some 0, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := fun _ => 1
  action := none
  handedDown := none
  handedFirst := some fun _ => 1

/-- The same with the posterior recorded as one half: a wrong record. -/
def wrong : QStepRecord 1 1 1 1 0 := { step with posterior := fun _ => 1 / 2 }

-- The check runs: evaluated at build time.
#guard step.check (1 / 100) 4
#guard !wrong.check (1 / 100) 4

/-- **The check passes the smallest record.** Proved by the kernel reducing
the check; no compiler axiom is used. -/
theorem check_step : step.check (1 / 100) 4 = true := by decide +kernel

/-- **The check refuses the record with the wrong posterior.** -/
theorem check_wrong : wrong.check (1 / 100) 4 = false := by decide +kernel

/-- So the smallest record, read over the reals, is valid at 3/100 but for
the rollout of the terms of `G`. -/
theorem step_valid : step.toReal.ValidButRollout (3 * ((1 / 100 : ℚ) : ℝ)) :=
  step.check_sound check_step

end QSmallest

end DarkTower.AIF

#print axioms DarkTower.AIF.QSmallest.check_step
#print axioms DarkTower.AIF.QStepRecord.check_sound
