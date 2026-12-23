import DarkTower.AIF.OutsideKindEnactedB

/-!
# Exact raw records for the optional outside stack

This is the record contract, not a producer. The linked kind is `true`, the
outside kind is `false`. The private O1 `none` tag never enters either outcome
alphabet. The generic trial record is used solely for its inference clauses;
there is no likelihood-precision payload or precision learning here.
-/

namespace DarkTower.AIF.OutsideKindRecord

open scoped BigOperators
open OutsideKindEnactedB

abbrev Outcomes (nL nE : ℕ) := Two (Fin nL) (Fin nE)
abbrev Joint (nL nE : ℕ) := ∀ m, Outcomes nL nE m
abbrev Tagged (nL nE : ℕ) := Σ m, Outcomes nL nE m

/-- A stored horizon-one upper node and its lower observations and records.
The legacy whole-count settings in `core` are not the per-kind settings. -/
structure Record {n₁ : ℕ} (below : RecLevel n₁) (nL nE nP nS nO nU : ℕ) where
  core : TrialRecord nP nS nO nU 1
  whole : Fin nO ≃ Joint nL nE
  tagged : Fin (Fintype.card (Tagged nL nE)) ≃ Tagged nL nE
  before : KindCounts (Fin nS) (Outcomes nL nE)
  after : KindCounts (Fin nS) (Outcomes nL nE)
  etaAC : ℝ
  rhoAC : KindForgetRates Bool
  bBefore : RawB (Fin nS) (Fin nU)
  bAfter : RawB (Fin nS) (Fin nU)
  etaB : ℝ
  omegaB : ForgetRate
  B : LearnedTransitions nS nU
  enacted : Option (Fin nU)
  link : Link (Fin nL) (Fin n₁)
  lower : Fin 2 → Option below.Rec
  passed : Fin 2 → Option (Fin n₁ → ℝ)
  outside : Fin 2 → Option (Supplied (Fin nE))

namespace Record

variable {n₁ nL nE nP nS nO nU : ℕ} {below : RecLevel n₁}
  (R : Record below nL nE nP nS nO nU)

/-- Linked input is the ascending lower estimate, never the outside vector.
Outside absence contributes the zero vector, not a synthetic outcome. -/
noncomputable def vec (t : Fin 2) : ∀ m, Outcomes nL nE m → ℝ
  | true => fun o => (R.passed t).elim 0 (fun x => R.link.ascend x o)
  | false => optionalOutsideVector (R.outside t)

def handedFor (t : Fin 2) : Option (Fin nO → ℝ) :=
  if ht : t.val = 0 then (R.core.step t).bind (·.handedFirst)
  else (R.core.step ⟨t.val - 1, by omega⟩).bind (·.handedDown)

noncomputable def aTerm (t : Fin 2) (m : Bool) (s : Fin nS) (o : Outcomes nL nE m) : ℝ :=
  R.vec t m o * R.core.smoothedAt t s

noncomputable def stream (t : ℕ) (w : Tagged nL nE) : ℝ :=
  if ht : t ≤ R.core.stop.val then
    R.vec ⟨t, lt_of_le_of_lt ht R.core.stop.isLt⟩ w.1 w.2
  else 0

noncomputable def initial : Fin nS → ℝ :=
  R.core.dHanded.getD (fun s => R.core.dBefore s / ∑ z, R.core.dBefore z)

theorem absent_vec (t : Fin 2) (h : R.outside t = none) (o : Fin nE) :
    R.vec t false o = 0 := by simp [vec, h, optionalOutsideVector]

theorem absent_aTerm (t : Fin 2) (h : R.outside t = none) (s : Fin nS) (o : Fin nE) :
    R.aTerm t false s o = 0 := by rw [aTerm, R.absent_vec t h, zero_mul]

/-- Check the rates declared by the caller, separately from generic validity. -/
def DeclaredRates (ρ : KindForgetRates Bool) : Prop := R.rhoAC = ρ

variable [NeZero nL] [NeZero nE]

noncomputable def rawKernel (s : Fin nS) (w : Tagged nL nE) : ℝ :=
  R.before.likelihood.A w.1 s w.2

/-- Absence mutes only the received outside factor, preserving the linked
factor of the raw soft likelihood. -/
theorem absent_factor (t : Fin 2) (h : R.outside t = none) (s : Fin nS) :
    softLikelihood R.rawKernel (fun w => R.vec t w.1 w.2) s =
      softLikelihood (fun z o => R.rawKernel z ⟨true, o⟩) (R.vec t true) s := by
  unfold softLikelihood
  rw [Fintype.prod_sigma, Fintype.prod_bool]
  show (∏ o : Outcomes nL nE true, R.rawKernel s ⟨true, o⟩ ^ R.vec t true o) *
    (∏ o : Outcomes nL nE false, R.rawKernel s ⟨false, o⟩ ^ R.vec t false o) = _
  simp only [R.absent_vec t h, Real.rpow_zero, Finset.prod_const_one, mul_one]

/-- Run-independent numeric B obligations. The statistic uses the stored raw
stream and the same prior and B as inference. `BValidFor` separately binds this
payload to a supplied execution, including the actual action. -/
structure BValid : Prop where
  table : R.B.Valid
  before_eq : ∀ u s s', R.B.before u s' s = R.bBefore.b u s s'
  after_eq : ∀ u s s', R.B.after u s' s = R.bAfter.b u s s'
  rates : R.B.eta = R.etaB ∧ R.B.omega = R.omegaB.val
  action : ∀ r, R.core.step 0 = some r → r.action = R.enacted
  active : R.enacted.isSome ↔ 0 < R.core.stop.val
  pair : ∃ x : Trial (Fin nS) (Joint nL nE) (Fin nU) 1,
    x.gen.model.q₀ = R.initial ∧ x.gen.model.B = R.bBefore.norm ∧
    R.B.pairMass = enactedPairMass x R.rawKernel R.stream R.enacted

/-- The upper contract, usable before proving the lower record assembly. -/
structure UpperValid : Prop where
  run : R.core.RunValid 0
  no_whole_counts : R.core.wholeCounts = none
  eta_nonneg : 0 ≤ R.etaAC
  d_nonneg : ∀ s, 0 ≤ R.core.dBefore s
  d_mass : 0 < ∑ s, R.core.dBefore s
  fixed_d : R.core.dBefore = R.core.dAfter
  fixed_e : R.core.eBefore = R.core.eAfter
  b : R.BValid
  model : ∀ t r, R.core.step t = some r →
    (∀ s o, r.A s o = ∏ m, R.before.likelihood.A m s (R.whole o m)) ∧
    (∀ τ o, r.C τ o = ∏ m, R.before.preference m (R.whole o m)) ∧
    r.B = R.bBefore.norm ∧ r.D = R.initial ∧ ∀ p, (r.E p).value = R.core.eBefore p
  passed_iff : ∀ t, (R.passed t).isSome ↔ t ≤ R.core.stop
  outside_active : ∀ t, R.core.stop < t → R.outside t = none
  receipt : ∀ t, t ≤ R.core.stop →
    R.core.rcv t = some (.soft _ (fun s i => R.rawKernel s (R.tagged i))
      (fun i => R.vec t (R.tagged i).1 (R.tagged i).2) 0)
  terminal : ∀ r, R.core.step R.core.stop = some r → r.action = none ∧ r.handedDown = none
  learn_a : ∀ m s o, R.after.a m s o = (R.rhoAC.a m).val * R.before.a m s o +
    R.etaAC * ∑ t : Fin 2, R.aTerm t m s o
  learn_c : ∀ m o, R.after.c m o = (R.rhoAC.c m).val * R.before.c m o +
    R.etaAC * ∑ t : Fin 2, R.vec t m o

/-- Exact validity of a single stacked record. No lower record is required
past the stop; no full stock kinds validity is required anywhere. -/
structure Valid : Prop where
  upper : R.UpperValid
  lower_iff : ∀ t, (R.lower t).isSome ↔ t ≤ R.core.stop
  lower_valid : ∀ t L, R.lower t = some L → below.Valid L 0
  handed_some : ∀ t, t ≤ R.core.stop → (R.handedFor t).isSome
  descend : ∀ t L d, R.lower t = some L → R.handedFor t = some d →
    ∃ d₁, below.handed L = some d₁ ∧
      ∀ s, d₁ s = ∑ o, R.link.toState (R.whole o true) s * d o
  ascend : ∀ t L, R.lower t = some L → R.passed t = below.passed L
  adjacent : ∀ L L', R.lower 0 = some L → R.lower 1 = some L' → below.Carries L L'

/-- Run-facing B attachment for the producer: use O2-1's payload predicate
and take the enacted option from the very run used by that predicate. -/
def BValidFor {lower : Level (Fin n₁)} {O₀ : Type} [Fintype O₀] [DecidableEq O₀]
    {K : Setup lower (Fin nL) (Fin nE) (Fin nS) (Fin nU) O₀}
    {c : State lower (Fin nS) (Fin nU) (Fin nL) (Fin nE)} {h : HandedDown (Fin nS)}
    (run : Run K c h) : Prop :=
  PayloadValidFor (Equiv.refl _) (Equiv.refl _) run R.B ∧ R.enacted = action run.stock

/-- Relate a stored record to the supplied runtime execution. Only the actual
lower runs through the stop are quantified. This predicate supplies no record
or lower-run existence theorem. -/
def Records {lower : Level (Fin n₁)}
    {O₀ : Type} [Fintype O₀] [DecidableEq O₀]
    {K : Setup lower (Fin nL) (Fin nE) (Fin nS) (Fin nU) O₀}
    {c : State lower (Fin nS) (Fin nU) (Fin nL) (Fin nE)} {h : HandedDown (Fin nS)}
    (R : Record K.lowerRecords nL nE nP nS nO nU) (run : Run K c h) : Prop :=
  R.BValidFor run ∧
  R.core.stop.val = run.stock.halt.stop ∧ R.core.dHanded = some h.first.p ∧
  R.before = c.1.1 ∧ R.after = afterAC run ∧
  R.bBefore = c.1.2 ∧ R.bAfter = afterB run ∧
  R.etaAC = K.ηAC ∧ R.rhoAC = K.ρAC ∧ R.link = K.link ∧
  (∀ s, R.core.dBefore s / (∑ z, R.core.dBefore z) = K.fixed.q₀ s) ∧
  (∀ step, R.core.step 0 = some step → ∀ p,
    R.core.eBefore p = K.habit.weight (step.policy p)) ∧
  (∀ ht : 0 < run.stock.halt.stop, R.lower 1 = some (run.stepOneRecord ht).val) ∧
  (∀ (t : Fin 2) (ht : t.val ≤ run.stock.halt.stop),
    R.core.smoothed t = some (outsideOptionalEstimate K.link
      ((K.upper c.1).trialFrom c.1.1 h) run.stock.halt.stopTemperature
      run.stock.halt.stop run.stock.passedTo t.val) ∧
    R.passed t = some (lower.estimate (run.stock.run t.val ht).1) ∧
    R.outside t = (run.stock.run t.val ht).2 ∧
    R.handedFor t = some (fun o => run.stock.predicted t.val (R.whole o)) ∧
    ∃ L, R.lower t = some L ∧ K.recording.Records (run.stock.run t.val ht).1 L) ∧
  ∀ t : Fin 2, run.stock.halt.stop < t.val → R.lower t = none

/-- Across upper runs, check the raw B state from which the next record's
inference is read, in addition to upper A/C and the actual lower seam. -/
def Carries (R' : Record below nL nE nP nS nO nU) : Prop :=
  RawB.CarriesB R.bAfter R'.bBefore ∧
  R'.before.a = R.after.a ∧ R'.before.c = R.after.c ∧
  R'.core.dBefore = R.core.dAfter ∧ R'.core.eBefore = R.core.eAfter ∧
  R'.whole = R.whole ∧ R'.link.toState = R.link.toState ∧
  ∀ L L', R.lower R.core.stop = some L → R'.lower 0 = some L' → below.Carries L L'

end Record

/-- Valid individual nodes and valid seams, in trial order. -/
def ValidStack {n₁ nL nE nP nS nO nU : ℕ} [NeZero nL] [NeZero nE]
    {below : RecLevel n₁} (rs : List (Record below nL nE nP nS nO nU)) : Prop :=
  (∀ r ∈ rs, r.Valid) ∧ rs.IsChain Record.Carries


namespace Examples

private abbrev oneVec : Fin 1 → ℝ := fun _ => 1

private def baseBelow : RecLevel 1 where
  Rec := Unit
  Valid := fun _ _ => True
  handed := fun _ => some oneVec
  passed := fun _ => some oneVec
  dCounts := fun _ => oneVec
  Carries := fun _ _ => True

private instance : ∀ m, Unique (Outcomes 1 1 m)
  | true => inferInstanceAs (Unique (Fin 1))
  | false => inferInstanceAs (Unique (Fin 1))

private def fixtureLink : Link (Fin 1) (Fin 1) :=
  ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩

private noncomputable def linkedRate : ForgetRate := ⟨9 / 10, by norm_num, by norm_num⟩
private noncomputable def declared : KindForgetRates Bool :=
  ⟨fun m => if m then linkedRate else .one, fun _ => .one⟩

private noncomputable def halfRate : ForgetRate := ⟨1 / 2, by norm_num, by norm_num⟩

private def ac (a c : Bool → ℝ) (ha : ∀ m, 0 < a m) (hc : ∀ m, 0 < c m) :
    KindCounts (Fin 1) (Outcomes 1 1) :=
  ⟨fun m _ _ => a m, fun m _ _ => ha m, fun m _ => c m, fun m _ => hc m⟩

private def raw (v : ℝ) (hv : 0 < v) : RawB (Fin 1) (Fin 1) := ⟨fun _ _ _ => v, fun _ _ _ => hv⟩

private def fixtureStep : StepRecord 1 1 1 1 1 where
  step := 0
  A := fun _ _ => 1
  B := fun _ _ _ => 1
  D := oneVec
  W := fun _ _ => 0
  C := fun _ _ => 1
  E := fun _ => ⟨1, .computed⟩
  beta0 := 1
  policy := fun _ _ => 0
  obs := 0
  priorUnder := fun _ => some oneVec
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some oneVec
  F := fun _ => ⟨some 0, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := oneVec
  logPrior := fun _ => some 0
  policyPrior := oneVec
  beta := 1
  stateEstimate := oneVec
  action := none
  handedDown := none
  handedFirst := some oneVec

private def early {α : Type} (v : α) (t : Fin 2) : Option α := if t = 0 then some v else none

private noncomputable def numbering : Fin (Fintype.card (Tagged 1 1)) ≃ Tagged 1 1 :=
  (Fintype.equivFin _).symm

private noncomputable def fixtureCore : TrialRecord 1 1 1 1 1 where
  stop := 0
  step := early fixtureStep
  rcv := early (.soft _ (fun _ _ => 1) (fun i => if (numbering i).1 then 1 else 0) 0)
  smoothed := early oneVec
  etaA := 0
  etaC := 0
  etaE := 0
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := early 0
  testBound := 0
  wholeCounts := none
  dBefore := oneVec
  dAfter := oneVec
  eBefore := oneVec
  eAfter := oneVec
  dHanded := some oneVec

private theorem fixtureStep_valid : fixtureStep.ValidAtStop
    (.soft _ (fun _ _ => 1) (fun i => if (numbering i).1 then 1 else 0) 0) 0 := by
  have hk (s : Fin 1) : softLikelihood (fun _ _ => (1 : ℝ))
      (fun i => if (numbering i).1 then 1 else 0) s = 1 := by simp [softLikelihood]
  refine {
    model := ?_, preference := ?_, belief := ?_, g := ?_, posterior := ?_,
    estimate := ?_, no_action := rfl, nothing_handed := rfl,
    obs_said := fun _ hh => by cases hh }
  · exact ⟨fun _ => by simp [IsDist, fixtureStep], fun _ _ => by simp [IsDist, fixtureStep],
      by simp [IsDist, fixtureStep], fun _ _ => by simp [fixtureStep]⟩
  · intro τ
    simp [IsDist, fixtureStep]
  · change fixtureStep.BeliefValidWith _ 0
    refine {
      first := fun _ _ => ⟨rfl, rfl⟩
      prior_iff := fun _ => by simp [fixtureStep]
      prior_dist := ?_
      belief_iff := fun _ => by simp [fixtureStep, StepRecord.evidenceWith, hk]
      belief_dist := ?_
      bayes := ?_
      zero_iff := ?_
      F_iff := fun _ => by simp [fixtureStep]
      logEvidence_iff := fun _ => by simp [fixtureStep]
      logEvidence_eq := ?_
      F_eq := ?_ }
    · intro p pr h
      obtain rfl := Option.some.inj h.symm
      simp [IsDist]
    · intro p b h
      obtain rfl := Option.some.inj h.symm
      simp [IsDist]
    · intro p pr b hp hb s
      obtain rfl := Option.some.inj hp.symm
      obtain rfl := Option.some.inj hb.symm
      simp [StepRecord.evidenceWith, hk]
    · intro p pr b hp hb s
      obtain rfl := Option.some.inj hp.symm
      obtain rfl := Option.some.inj hb.symm
      simp [hk]
    · intro p pr l hp hl
      obtain rfl := Option.some.inj hp.symm
      obtain rfl := Option.some.inj hl.symm
      simp [StepRecord.evidenceWith, hk]
    · intro p f fb l h1 h2 h3
      obtain rfl := Option.some.inj h1.symm
      obtain rfl := Option.some.inj h2.symm
      obtain rfl := Option.some.inj h3.symm
      simp
  · refine {
      risk_eq := ?_, ambiguity_eq := ?_, novelty_eq := ?_, sum_eq := ?_,
      novelty_zero := fun _ _ _ => rfl, ambiguity_zero := fun _ _ _ => rfl }
    · intro p b hb
      obtain rfl := Option.some.inj hb.symm
      simp [StepRecord.riskOf, fixtureStep, StepRecord.predOutcome, StepRecord.predState]
    · intro p b hb
      obtain rfl := Option.some.inj hb.symm
      simp [StepRecord.ambiguityOf, fixtureStep]
    · intro p b hb
      obtain rfl := Option.some.inj hb.symm
      simp [StepRecord.noveltyOf, fixtureStep]
    · intro p hb
      simp [fixtureStep]
  · refine {
      beta0_pos := by simp [fixtureStep], beta_pos := by simp [fixtureStep]
      habit_nonneg := fun _ => by simp [fixtureStep]
      posterior_dist := by simp [IsDist, fixtureStep]
      prior_dist := by simp [IsDist, fixtureStep]
      logPosterior_iff := fun _ => by simp [StepRecord.Live, fixtureStep]
      logPrior_iff := fun _ => by simp [StepRecord.Live, fixtureStep]
      posterior_none := fun _ h => by simp [fixtureStep] at h
      prior_none := fun _ h => by simp [fixtureStep] at h
      posterior_exp := ?_, prior_exp := ?_, posterior_odds := ?_, prior_odds := ?_
      precision := by simp [fixtureStep] }
    · intro p l hl
      obtain rfl := Option.some.inj hl.symm
      simp [fixtureStep]
    · intro p l hl
      obtain rfl := Option.some.inj hl.symm
      simp [fixtureStep]
    · intro p q lp lq fp fq h1 h2 h3 h4
      obtain rfl := Option.some.inj h1.symm
      obtain rfl := Option.some.inj h2.symm
      obtain rfl := Option.some.inj h3.symm
      obtain rfl := Option.some.inj h4.symm
      simp [fixtureStep, StepRecord.score]
    · intro p q lp lq h1 h2
      obtain rfl := Option.some.inj h1.symm
      obtain rfl := Option.some.inj h2.symm
      simp [fixtureStep, StepRecord.score]
  · intro s
    simp [fixtureStep, StepRecord.beliefMass]

private theorem fixtureCore_valid : fixtureCore.RunValid 0 where
  step_iff := fun t => by simp [fixtureCore, early]
  rcv_iff := fun t => by simp [fixtureCore, early]
  smoothed_iff := fun t => by simp [fixtureCore, early]
  index := fun t r hr => by
    fin_cases t <;> simp [fixtureCore, early, fixtureStep] at hr ⊢
    subst r
    rfl
  same := fun t t' r r' hr hr' => by
    fin_cases t <;> fin_cases t' <;> simp [fixtureCore, early] at hr hr'
    subst r
    subst r'
    simp
  before := fun t _ _ ht => absurd ht (by simp [fixtureCore])
  atStop := fun r rc hr hc => by
    obtain rfl := Option.some.inj hr.symm
    obtain rfl := Option.some.inj hc.symm
    exact fixtureStep_valid
  chain_none := fun t _ r' r'' hr hr' => by
    fin_cases t <;> simp [fixtureCore, early] at hr hr'
  chain_some := fun t _ r' r'' hr hr' => by
    fin_cases t <;> simp [fixtureCore, early] at hr hr'
  chain_F := fun t _ r' r'' hr hr' => by
    fin_cases t <;> simp [fixtureCore, early] at hr hr'
  handed_D := fun d hd => by
    obtain rfl := Option.some.inj hd.symm
    refine ⟨by simp [IsDist], ?_⟩
    intro t r hr
    fin_cases t <;> simp [fixtureCore, early] at hr
    subst r
    rfl
  smoothed_dist := fun t x hx => by
    fin_cases t <;> simp [fixtureCore, early] at hx
    subst x
    simp [IsDist]
  smoothed_stop := fun r x hr hx s => by
    obtain rfl := Option.some.inj hr.symm
    obtain rfl := Option.some.inj hx.symm
    simp [fixtureStep]
  test_iff := fun t => by simp [fixtureCore, early]
  test_met := fun _ _ hv => by
    obtain rfl := Option.some.inj hv.symm
    exact le_rfl
  test_not_before := fun t _ ht => absurd ht (by simp [fixtureCore])

private noncomputable def good : Record baseBelow 1 1 1 1 1 1 where
  core := fixtureCore
  whole := Equiv.ofUnique _ _
  tagged := numbering
  before := ac (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)
  after := ac (fun m => if m then 19 / 10 else 1) (fun m => if m then 2 else 1)
    (fun m => by cases m <;> norm_num) (fun m => by cases m <;> norm_num)
  etaAC := 1
  rhoAC := declared
  bBefore := raw 2 (by norm_num)
  bAfter := raw 1 one_pos
  etaB := 1
  omegaB := halfRate
  B := ⟨fun _ _ _ => 2, fun _ _ _ => 1, 1 / 2, 1, fun _ _ _ => 0⟩
  enacted := none
  link := fixtureLink
  lower := early ()
  passed := early oneVec
  outside := fun _ => none

private def fixtureForward : PolicyRollout.ForwardModel (Fin 1) (Joint 1 1) (Fin 1) where
  B := fun _ _ _ => 1
  B_nonneg := fun _ _ _ => zero_le_one
  B_rowsum := fun _ _ => by simp
  A := fun _ _ => 1
  A_nonneg := fun _ _ => zero_le_one
  A_colsum := fun _ => by simp
  q₀ := oneVec
  q₀_nonneg := fun _ => zero_le_one
  q₀_sum := by simp

private noncomputable def fixtureTrial : Trial (Fin 1) (Joint 1 1) (Fin 1) 1 :=
  good.before.trial fixtureForward (Habit.uniform _) ⟨1, one_pos⟩ Nat.one_pos

/-- The unmodified early-stop fixture satisfies the whole contract. -/
theorem reference_valid : good.Valid := by
  have hl (o : Fin 1) : good.link.ascend oneVec o = 1 := by simp [good, fixtureLink, Link.ascend]
  have hv : good.vec 0 true = oneVec := by ext o; exact hl o
  have ha (m : Bool) (s : Fin 1) (o : Outcomes 1 1 m) :
      good.before.likelihood.A m s o = 1 := by
    cases m <;> simp [good, KindCounts.likelihood, KindCounts.aTotal, ac]
  refine {
    upper := ?_
    lower_iff := fun t => by simp [good, fixtureCore, early]
    lower_valid := fun _ _ _ => True.intro
    handed_some := ?_
    descend := ?_
    ascend := ?_
    adjacent := fun _ _ _ _ => True.intro }
  · refine {
      run := fixtureCore_valid
      no_whole_counts := rfl
      eta_nonneg := zero_le_one
      d_nonneg := fun _ => zero_le_one
      d_mass := by change 0 < ∑ _ : Fin 1, (1 : ℝ); simp
      fixed_d := rfl
      fixed_e := rfl
      b := ?_
      model := ?_
      passed_iff := fun t => by simp [good, fixtureCore, early]
      outside_active := fun _ _ => rfl
      receipt := ?_
      terminal := ?_
      learn_a := ?_
      learn_c := ?_ }
    · refine {
        table := ⟨by norm_num [good], by norm_num [good], zero_le_one,
          fun _ _ _ => by norm_num [good], fun _ _ _ => by norm_num [good]⟩
        before_eq := fun _ _ _ => rfl
        after_eq := fun _ _ _ => rfl
        rates := ⟨rfl, rfl⟩
        action := ?_
        active := by simp [good, fixtureCore]
        pair := ⟨fixtureTrial, rfl, ?_, rfl⟩ }
      · intro r hr
        obtain rfl := Option.some.inj hr.symm
        rfl
      · ext u s s'
        norm_num [fixtureTrial, fixtureForward, KindCounts.trial, Modal.whole, RawB.norm, good, raw]
    · intro t r hr
      fin_cases t <;> simp [good, fixtureCore, early] at hr
      subst r
      refine ⟨fun s o => by simp [fixtureStep, ha], fun τ o => ?_, ?_, rfl, fun _ => rfl⟩
      · have hc (m : Bool) (o : Outcomes 1 1 m) : good.before.preference m o = 1 := by
          cases m <;> simp [good, KindCounts.preference, KindCounts.cTotal, ac]
        simp [fixtureStep, hc]
      · ext u s s'
        norm_num [fixtureStep, RawB.norm, good, raw]
    · intro t ht
      have hzero : t = 0 := le_zero_iff.mp ht
      subst t
      change some (Rcv.soft _ (fun _ _ => 1) (fun i => if (numbering i).1 then 1 else 0) 0) = _
      congr 2
      · funext s i
        exact (ha _ s _).symm
      · funext i
        change (if (numbering i).1 then 1 else 0) = good.vec 0 (numbering i).1 (numbering i).2
        rcases numbering i with ⟨m, o⟩
        cases m
        · exact (good.absent_vec 0 rfl o).symm
        · exact (congrFun hv o).symm
    · intro r hr
      obtain rfl := Option.some.inj hr.symm
      exact ⟨rfl, rfl⟩
    · intro m s o
      cases m
      · have hz (t : Fin 2) : good.aTerm t false s o = 0 := good.absent_aTerm t rfl s o
        simp only [hz, Finset.sum_const_zero, mul_zero, add_zero]
        simp [good, ac, declared, ForgetRate.one]
      · have h0 : good.aTerm 0 true s o = 1 := by
          rw [Record.aTerm, hv]
          simp [TrialRecord.smoothedAt, good, early, fixtureCore]
        have h1 : good.aTerm 1 true s o = 0 := by
          simp [Record.aTerm, Record.vec, TrialRecord.smoothedAt, good, early, fixtureCore]
        rw [Fin.sum_univ_two, h0, h1]
        norm_num [good, declared, linkedRate, ac]
    · intro m o
      cases m
      · have hz (t : Fin 2) : good.vec t false o = 0 := good.absent_vec t rfl o
        simp only [hz, Finset.sum_const_zero, mul_zero, add_zero]
        simp [good, ac, declared, ForgetRate.one]
      · have h0 := congrFun hv o
        have h1 : good.vec 1 true o = 0 := by simp [Record.vec, good, early]
        rw [Fin.sum_univ_two, h0, h1]
        norm_num [good, ac, declared, ForgetRate.one]
  · intro t ht
    have hzero : t = 0 := le_zero_iff.mp ht
    subst t
    rfl
  · intro t L d ht hd
    fin_cases t <;> simp [good, early] at ht
    obtain rfl := Option.some.inj hd.symm
    exact ⟨oneVec, rfl, fun s => by simp [good, fixtureLink]⟩
  · intro t L ht
    fin_cases t <;> simp [good, early] at ht
    rfl

private noncomputable def shared : Record baseBelow 1 1 1 1 1 1 :=
  { good with
    rhoAC := { good.rhoAC with a := fun _ => linkedRate }
    after := ac (fun m => if m then 19 / 10 else 9 / 10) (fun m => if m then 2 else 1)
      (fun m => by cases m <;> norm_num) (fun m => by cases m <;> norm_num) }

theorem reference_declared_rates : good.DeclaredRates declared := rfl

theorem shared_outside_rate_refused : ¬ shared.DeclaredRates declared := by
  intro h
  have hh := congrArg (fun ρ : KindForgetRates Bool => (ρ.a false).val) h
  norm_num [shared, declared, linkedRate, ForgetRate.one] at hh

private noncomputable def changedD : Record baseBelow 1 1 1 1 1 1 :=
  { good with core := { good.core with dAfter := fun _ => 2 } }

theorem changed_d_refused : ¬ changedD.Valid := by
  intro h
  have hh := congrFun h.upper.fixed_d 0
  norm_num [changedD, good, fixtureCore] at hh

private noncomputable def changedE : Record baseBelow 1 1 1 1 1 1 :=
  { good with core := { good.core with eAfter := fun _ => 3 } }

theorem changed_e_refused : ¬ changedE.Valid := by
  intro h
  have hh := congrFun h.upper.fixed_e 0
  norm_num [changedE, good, fixtureCore] at hh

private noncomputable def phantom : Record baseBelow 1 1 1 1 1 1 :=
  { good with
    after := ac (fun m => if m then 19 / 10 else 2) (fun m => if m then 2 else 1)
      (fun m => by cases m <;> norm_num) (fun m => by cases m <;> norm_num) }

theorem absent_outside_a_refused : ¬ phantom.Valid := by
  intro h
  have hh := h.upper.learn_a false 0 (0 : Fin 1)
  have hz (t : Fin 2) : phantom.aTerm t false 0 (0 : Fin 1) = 0 :=
    phantom.absent_aTerm t rfl 0 0
  simp only [hz, Finset.sum_const_zero, mul_zero, add_zero] at hh
  norm_num [phantom, good, ac, declared, ForgetRate.one] at hh

/-- The next node starts from the old B while all other carry payloads agree.
The next B sidecar also faithfully reports the old raw before it was given. -/
private noncomputable def resetB : Record baseBelow 1 1 1 1 1 1 :=
  { good with before := good.after
              after := ac (fun m => if m then 271 / 100 else 1) (fun m => if m then 3 else 1)
                (fun m => by cases m <;> norm_num) (fun m => by cases m <;> norm_num) }

/-- The reset is internally well-formed; only its seam to `good` is invalid. -/
theorem reset_valid : resetB.Valid := by
  have ha (m : Bool) (s : Fin 1) (o : Outcomes 1 1 m) :
      resetB.before.likelihood.A m s o = 1 := by
    cases m <;> norm_num [resetB, good, KindCounts.likelihood, KindCounts.aTotal, ac]
  have hc (m : Bool) (o : Outcomes 1 1 m) : resetB.before.preference m o = 1 := by
    cases m <;> norm_num [resetB, good, KindCounts.preference, KindCounts.cTotal, ac]
  refine { reference_valid with upper := {
    reference_valid.upper with b := ?_, model := ?_, receipt := ?_, learn_a := ?_, learn_c := ?_ } }
  · refine { reference_valid.upper.b with pair := ⟨fixtureTrial, rfl, ?_, rfl⟩ }
    ext u s s'
    norm_num [fixtureTrial, fixtureForward, KindCounts.trial, Modal.whole, RawB.norm, resetB, good, raw]
  · intro t r hr
    obtain ⟨_, _, hb, hd, he⟩ := reference_valid.upper.model t r hr
    fin_cases t <;> simp [resetB, good, fixtureCore, early] at hr
    subst r
    exact ⟨fun s o => by simp [fixtureStep, ha], fun τ o => by simp [fixtureStep, hc], hb, hd, he⟩
  · intro t ht
    have hk : resetB.rawKernel = good.rawKernel := by
      funext s w
      rw [Record.rawKernel, ha]
      cases w with
      | mk m o => cases m <;> simp [Record.rawKernel, good, KindCounts.likelihood, KindCounts.aTotal, ac]
    rw [show resetB.core.rcv = good.core.rcv from rfl, hk]
    exact reference_valid.upper.receipt t ht
  · intro m s o
    have hterm (t : Fin 2) : resetB.aTerm t m s o = good.aTerm t m s o := rfl
    simp only [hterm]
    cases m
    · have hz (t : Fin 2) : good.aTerm t false s o = 0 := good.absent_aTerm t rfl s o
      simp only [hz, Finset.sum_const_zero, mul_zero, add_zero]
      simp [resetB, good, ac, declared, ForgetRate.one]
    · have h0 : good.aTerm 0 true s o = 1 := by
        simp [Record.aTerm, Record.vec, TrialRecord.smoothedAt, good, early, fixtureCore,
          Link.ascend, fixtureLink]
      have h1 : good.aTerm 1 true s o = 0 := by simp [Record.aTerm, Record.vec, good, early]
      rw [Fin.sum_univ_two, h0, h1]
      norm_num [resetB, good, ac, declared, linkedRate]
  · intro m o
    have hv (t : Fin 2) : resetB.vec t m o = good.vec t m o := rfl
    simp only [hv]
    cases m
    · have hz (t : Fin 2) : good.vec t false o = 0 := good.absent_vec t rfl o
      simp only [hz, Finset.sum_const_zero, mul_zero, add_zero]
      simp [resetB, good, ac, declared, ForgetRate.one]
    · have h0 : good.vec 0 true o = 1 := by simp [Record.vec, good, early, Link.ascend, fixtureLink]
      have h1 : good.vec 1 true o = 0 := by simp [Record.vec, good, early]
      rw [Fin.sum_univ_two, h0, h1]
      norm_num [resetB, good, ac, declared, ForgetRate.one]

/-- A normalized-row check cannot distinguish the stale raw row in this seam. -/
theorem reset_normalized_b_unchanged : resetB.bBefore.norm = good.bAfter.norm := by
  ext u s s'
  norm_num [resetB, good, raw, RawB.norm]

theorem unchanged_raw_b_refused : ¬ ValidStack [good, resetB] := by
  intro h
  have hh : good.Carries resetB := List.isChain_pair.mp h.2
  have hcell := congrFun (congrFun (congrFun hh.1 0) 0) 0
  norm_num [resetB, good, raw] at hcell

#print axioms reference_valid
#print axioms reset_valid
#print axioms reset_normalized_b_unchanged
#print axioms shared_outside_rate_refused
#print axioms changed_d_refused
#print axioms changed_e_refused
#print axioms absent_outside_a_refused
#print axioms unchanged_raw_b_refused

end Examples
end DarkTower.AIF.OutsideKindRecord
