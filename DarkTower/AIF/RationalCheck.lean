import DarkTower.AIF.StepRecord

/-!
# A check of a step record over the rationals

(Header written at the end; diagram queue DQ11.)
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

end QStepRecord

end DarkTower.AIF
