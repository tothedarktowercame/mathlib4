import DarkTower.AIF.CascadeBuildEvidence
import DarkTower.AIF.CascadeBuildTermination

/-!
# Evidence-licensed hand-over

Structure learning commits at an odds threshold
(`futon2/holes/labs/wm-contract/refs/friston2025reasoning.txt:600-606`), stops
growth when no augmentation is selected
(`futon2/holes/labs/wm-contract/refs/friston2023ssl.txt:95-101`), and derives
the model prior from expected free energy (ibid., lines 444-448). The
operator-owned threshold and support for a run that reaches its build bound
are War Machine design choices.

Verdicts on distinct patterns are treated as conditionally independent given
their hidden fit facts. This is the factorisation expressed by the pattern
index of `Readers.reader`; consequently `builtLogOdds` adds their individual
log odds. Joinings remain outside this evidence sum because the current model
has no joining-fit reader.
-/

namespace DarkTower.AIF.CascadeBuild

variable {ι J E X : Type} [Fintype E]

/-- Operator-owned threshold for evidence-licensed hand-over. -/
structure HandOverThreshold where
  owner : String
  value : ℝ
  nonnegative : 0 ≤ value

/-- An untried addition is compared using only hidden-fit prior odds and the
EFE-derived structural prior. -/
noncomputable def untriedLogOdds (π₀ gParent gAugmented : ℝ) : ℝ :=
  fitPriorLogOdds π₀ + priorDiff gParent gAugmented

/-- Evidence state for one candidate addition. -/
inductive AdditionEvidence
  | tried (verdict : Verdict)
  | untried
  deriving DecidableEq

/-- All data required to compare one candidate with its parent structure. -/
structure CandidateDatum where
  evidence : AdditionEvidence
  gParent : ℝ
  gAugmented : ℝ
  prior : ℝ

/-- Log odds for a tried or untried candidate. -/
noncomputable def candidateLogOdds (R : Readers ι J E X) (i : ι)
    (d : CandidateDatum) : ℝ :=
  match d.evidence with
  | .tried v => additionLogOdds R i v d.gParent d.gAugmented d.prior
  | .untried => untriedLogOdds d.prior d.gParent d.gAugmented

/-- No fresh candidate has positive addition log odds. -/
def NoCandidateImproves [Fintype ι] [DecidableEq ι]
    (R : Readers ι J E X) (data : ι → CandidateDatum) (p : Partial ι J) : Prop :=
  ∀ i, i ∉ p.squares → ¬ 0 < candidateLogOdds R i (data i)

/-- On all-tried data, the candidate predicate agrees with the earlier
`NoAdditionImproves`, restricted to candidates fresh for `p`. -/
theorem noCandidateImproves_tried_iff [Fintype ι] [DecidableEq ι]
    (R : Readers ι J E X) (verdict : ι → Verdict)
    (gParent gAugmented prior : ι → ℝ) (p : Partial ι J) :
    NoCandidateImproves R (fun i =>
      ⟨.tried (verdict i), gParent i, gAugmented i, prior i⟩) p ↔
      ∀ i, i ∉ p.squares →
        ¬ ImprovesBy R i (verdict i) (gParent i) (gAugmented i) (prior i) := by
  rfl

/-- Evidence accumulated by the patterns already in a partial cascade.
Untried patterns contribute no verdict evidence to this sum. -/
noncomputable def builtLogOdds [DecidableEq ι] (R : Readers ι J E X)
    (data : ι → CandidateDatum) (sq : Finset ι) : ℝ :=
  ∑ i ∈ sq, match (data i).evidence with
    | .tried v => additionLogOdds R i v (data i).gParent (data i).gAugmented (data i).prior
    | .untried => 0

/-- Hand-over is licensed by sufficient evidence for what is built, or by
the absence of an improving fresh candidate. -/
def Licensed [Fintype ι] [DecidableEq ι] (thr : HandOverThreshold)
    (R : Readers ι J E X) (data : ι → CandidateDatum) (p : Partial ι J) : Prop :=
  thr.value ≤ builtLogOdds R data p.squares ∨ NoCandidateImproves R data p

/-- A licensed policy is tidy and either hands over a good cascade with a
licence at its declared horizon, or reaches that horizon without hand-over.
Evidence is step-indexed; this first formulation reads its `T` snapshot. -/
def LicensedPolicy [Fintype ι] [DecidableEq ι] [DecidableEq J] {T : ℕ}
    (good : Finset ι → Finset J → Prop) (thr : HandOverThreshold)
    (R : Readers ι J E X) (data : ℕ → ι → CandidateDatum)
    (π : Fin T → Move ι J) : Prop :=
  Tidy (List.ofFn π) start ∧
    ((HandsOver π ∧ good (built π).1 (built π).2 ∧ Licensed thr R (data T) (stateOf π)) ∨
      termination π = .boundReached)

open scoped Classical in
/-- Habit that supports exactly evidence-licensed or bound-reached tidy build
sequences. -/
noncomputable def licensedHabit [Fintype ι] [DecidableEq ι] [DecidableEq J] {T : ℕ}
    (good : Finset ι → Finset J → Prop) (thr : HandOverThreshold)
    (R : Readers ι J E X) (data : ℕ → ι → CandidateDatum)
    (E₀ : Habit (Policy (Move ι J) T)) : Habit (Policy (Move ι J) T) where
  weight := fun π => if LicensedPolicy good thr R data π then E₀.weight π else 0
  nonneg := fun π => by split_ifs <;> simp_all [E₀.nonneg]

theorem licensedHabit_weight_of_tidy_boundReached [Fintype ι] [DecidableEq ι]
    [DecidableEq J] {T : ℕ} (good : Finset ι → Finset J → Prop)
    (thr : HandOverThreshold) (R : Readers ι J E X)
    (data : ℕ → ι → CandidateDatum) (E₀ : Habit (Policy (Move ι J) T))
    (π : Policy (Move ι J) T) (htidy : Tidy (List.ofFn π) start)
    (hbound : termination π = .boundReached) :
    (licensedHabit good thr R data E₀).weight π = E₀.weight π := by
  simp [licensedHabit, LicensedPolicy, htidy, hbound]

theorem licensedHabit_weight_of_handsOver_unlicensed [Fintype ι] [DecidableEq ι]
    [DecidableEq J] {T : ℕ} (good : Finset ι → Finset J → Prop)
    (thr : HandOverThreshold) (R : Readers ι J E X)
    (data : ℕ → ι → CandidateDatum) (E₀ : Habit (Policy (Move ι J) T))
    (π : Policy (Move ι J) T) (hh : HandsOver π)
    (hn : ¬ Licensed thr R (data T) (stateOf π)) :
    (licensedHabit good thr R data E₀).weight π = 0 := by
  have hterm : termination π ≠ .boundReached := by
    intro hb
    exact (termination_boundReached_iff π).mp hb hh
  simp [licensedHabit, LicensedPolicy, hn, hterm]

theorem licensedHabit_eq_buildHabit_of_handsOver [Fintype ι] [DecidableEq ι]
    [DecidableEq J] {T : ℕ} (good : Finset ι → Finset J → Prop)
    (thr : HandOverThreshold) (R : Readers ι J E X)
    (data : ℕ → ι → CandidateDatum) (E₀ : Habit (Policy (Move ι J) T))
    (π : Policy (Move ι J) T) (hh : HandsOver π)
    (hlic : ∀ step, Licensed thr R (data step) (stateOf π)) :
    (licensedHabit good thr R data E₀).weight π = (buildHabit good E₀).weight π := by
  have hterm : termination π ≠ .boundReached := by
    intro hb
    exact (termination_boundReached_iff π).mp hb hh
  by_cases ha : Allowable good π
  · have hlp : LicensedPolicy good thr R data π :=
      ⟨ha.2.1, Or.inl ⟨ha.1, ha.2.2, hlic T⟩⟩
    simp [licensedHabit, buildHabit, ha, hlp]
  · have hnot : ¬ LicensedPolicy good thr R data π := by
      intro h
      exact ha ⟨hh, h.1, (h.2.resolve_right hterm).2.1⟩
    simp [licensedHabit, buildHabit, ha, hnot]

/-- The zero-horizon empty sequence witnesses non-emptiness without requiring
a supply of fresh additions. -/
theorem exists_licensedPolicy_zero [Fintype ι] [DecidableEq ι] [DecidableEq J]
    (good : Finset ι → Finset J → Prop) (thr : HandOverThreshold)
    (R : Readers ι J E X) (data : ℕ → ι → CandidateDatum) :
    ∃ π : Fin 0 → Move ι J, LicensedPolicy good thr R data π := by
  obtain ⟨π, ht, hb⟩ := (exists_tidy_boundReached_zero (ι := ι) (J := J))
  exact ⟨π, ht, Or.inr hb⟩

/-- Odds 9 pass a threshold of 4 and fail a threshold of 20; monotonicity of
log turns this into the corresponding log-odds licensing example. -/
theorem nine_odds_threshold_example :
    Real.log 4 < Real.log 9 ∧ Real.log 9 < Real.log 20 := by
  constructor <;> exact Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)

/-- A fits verdict of reliability `9/10` at prior `1/2` has posterior odds
`9`; together with `nine_odds_threshold_example`, it is licensed at log
threshold `log 4` and not at `log 20`. -/
theorem reliability_nine_tenths_odds :
    (((9 : ℝ) / 10) / ((1 : ℝ) / 10)) *
      (((1 : ℝ) / 2) / (1 - (1 : ℝ) / 2)) = 9 := by
  norm_num

/-! ## Repairs: positive horizons and evidence at hand-over -/

/-- With at least `T` available patterns, there is a tidy sequence of `T`
distinct square additions that reaches the bound without handing over. -/
theorem exists_tidy_boundReached_of_card_le [Fintype ι] [DecidableEq ι]
    [DecidableEq J] {T : ℕ} (hcard : T ≤ Fintype.card ι) :
    ∃ π : Fin T → Move ι J,
      Tidy (List.ofFn π) start ∧ termination π = .boundReached := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let f : Fin T → ι := fun k => e.symm (Fin.castLE hcard k)
  have hf : Function.Injective f := e.symm.injective.comp (Fin.castLE_injective hcard)
  let π : Fin T → Move ι J := fun k => .addSquare (f k)
  have hlist : List.ofFn π = (List.ofFn f).map Move.addSquare := by
    apply List.ext_get
    · simp
    · intro n hn₁ hn₂
      simp [π]
  have ht : Tidy (List.ofFn π) start := by
    rw [hlist]
    exact tidy_addSquares (List.ofFn f) ((List.nodup_ofFn).2 hf) start rfl (by simp [start])
  refine ⟨π, ht, (termination_boundReached_iff π).2 ?_⟩
  rw [HandsOver, stateOf, hlist]
  intro hne
  exact hne ((run_addSquares (J := J) (List.ofFn f) start rfl).2.2)

/-- Hence the fresh-addition witness is a licensed policy at every horizon
bounded by the pattern cardinality. -/
theorem exists_licensedPolicy_of_card_le [Fintype ι] [DecidableEq ι]
    [DecidableEq J] {T : ℕ} (hcard : T ≤ Fintype.card ι)
    (good : Finset ι → Finset J → Prop) (thr : HandOverThreshold)
    (R : Readers ι J E X) (data : ℕ → ι → CandidateDatum) :
    ∃ π : Fin T → Move ι J, LicensedPolicy good thr R data π := by
  obtain ⟨π, ht, hb⟩ := exists_tidy_boundReached_of_card_le (ι := ι) (J := J) hcard
  exact ⟨π, ht, Or.inr hb⟩

/-- State immediately before move `t`. -/
def stateBefore {T : ℕ} [DecidableEq ι] [DecidableEq J]
    (π : Fin T → Move ι J) (t : Fin T) : Partial ι J :=
  run (List.ofFn (fun k : Fin t => π ⟨k, lt_trans k.isLt t.isLt⟩)) start

/-- The move at `t` is an effective hand-over. -/
def IsHandOverStep {T : ℕ} [DecidableEq ι] [DecidableEq J]
    (π : Fin T → Move ι J) (t : Fin T) : Prop :=
  π t = .handOver ∧ (stateBefore π t).phase = .building

/-- The first effective hand-over step, if one exists. -/
noncomputable def handOverStep {T : ℕ} [DecidableEq ι] [DecidableEq J]
    (π : Fin T → Move ι J) : Option (Fin T) := by
  classical
  let s := Finset.univ.filter (IsHandOverStep π)
  exact if h : s.Nonempty then some (s.min' h) else none

/-- Licence evaluated with the evidence snapshot at the actual hand-over
step. The structural state remains the final state, whose built sets equal
those at hand-over because later moves cannot change them. -/
def LicensedAtHandOver [Fintype ι] [DecidableEq ι] [DecidableEq J] {T : ℕ}
    (thr : HandOverThreshold) (R : Readers ι J E X)
    (data : ℕ → ι → CandidateDatum) (π : Fin T → Move ι J) : Prop :=
  match handOverStep π with
  | some t => Licensed thr R (data t) (stateOf π)
  | none => False

/-- For constant evidence, reading at the hand-over step agrees with reading
at the horizon whenever an effective hand-over exists. -/
theorem licensedAtHandOver_const_iff [Fintype ι] [DecidableEq ι] [DecidableEq J]
    {T : ℕ} (thr : HandOverThreshold) (R : Readers ι J E X)
    (datum : ι → CandidateDatum) (π : Fin T → Move ι J) (t : Fin T)
    (ht : handOverStep π = some t) :
    LicensedAtHandOver thr R (fun _ => datum) π ↔
      Licensed thr R datum (stateOf π) := by
  simp [LicensedAtHandOver, ht]

/-! ## Concrete two-pattern licence example -/

/-- A two-pattern reader with reliability `9/10` and no other informative
modalities. -/
noncomputable def twoPatternReaders : Readers (Fin 2) Unit Unit Unit where
  reader := fun _ b v => match b, v with
    | true, .fits => 9 / 10
    | true, .doesNot => 1 / 10
    | true, .couldNotSay => 0
    | false, .fits => 1 / 10
    | false, .doesNot => 9 / 10
    | false, .couldNotSay => 0
  reader_nonneg := by intros; split <;> positivity
  reader_sum := by
    intro i b
    rw [show (Finset.univ : Finset Verdict) = {.fits, .doesNot, .couldNotSay} by decide]
    cases b <;> simp <;> norm_num
  ran := fun _ _ _ _ => 1
  ran_nonneg := by intros; norm_num
  ran_sum := by simp
  review := fun _ _ _ v => if v = .fits then 1 else 0
  review_nonneg := by intros; split_ifs <;> positivity
  review_sum := by intros; simp

/-- The two moves used by the example: add pattern `0`, then hand over. -/
def twoPatternPolicy : Fin 2 → Move (Fin 2) Unit
  | ⟨0, _⟩ => .addSquare 0
  | ⟨1, _⟩ => .handOver

/-- Concrete evidence: pattern 0 was tried and fit at prior `1/2`; pattern 1
is untried at prior `9/10`, so it still improves when the G values are equal. -/
noncomputable def twoPatternData : Fin 2 → CandidateDatum
  | 0 => ⟨.tried .fits, 0, 0, 1 / 2⟩
  | 1 => ⟨.untried, 0, 0, 9 / 10⟩

/-- Fully concrete statement of the intended worked example. Its threshold
arithmetic is proved by `reliability_nine_tenths_odds` and
`nine_odds_threshold_example`; expanding the finite build state is left as a
named statement rather than hidden behind evaluation. A direct proof reduces
to the right log inequalities, but the current simplifier does not normalize
the dependent `Fin 2` policy through `List.ofFn`, `run`, and `stateOf`; the
missing non-computational helper is
`(stateOf twoPatternPolicy).squares = {0}`. -/
def TwoPatternLicenceExampleStatement : Prop :=
  Licensed ⟨"operator", Real.log 4, Real.log_nonneg (by norm_num)⟩
      twoPatternReaders twoPatternData (stateOf twoPatternPolicy) ∧
    ¬ (Real.log 20 ≤ builtLogOdds twoPatternReaders twoPatternData
      (stateOf twoPatternPolicy).squares) ∧
    ¬ NoCandidateImproves twoPatternReaders twoPatternData (stateOf twoPatternPolicy)

theorem twoPatternPolicy_squares : (stateOf twoPatternPolicy).squares = {0} := by
  decide

theorem twoPatternPolicy_state :
    stateOf twoPatternPolicy =
      ⟨{0}, (∅ : Finset Unit), Phase.justHanded, (none : Option (Fin 2))⟩ := by
  decide

theorem twoPatternLicenceExample : TwoPatternLicenceExampleStatement := by
  unfold TwoPatternLicenceExampleStatement Licensed NoCandidateImproves builtLogOdds
  rw [twoPatternPolicy_squares]
  simp [twoPatternData, twoPatternReaders, candidateLogOdds, additionLogOdds,
    untriedLogOdds, fitPriorLogOdds, fitEvidenceDiff, priorDiff]
  have hhalf : Real.log ((2 : ℝ)⁻¹ / (1 - 2⁻¹)) = 0 := by norm_num
  have hfit : Real.log ((9 : ℝ) / 10) + Real.log 10 = Real.log 9 := by
    rw [← Real.log_mul (by norm_num : (9 / 10 : ℝ) ≠ 0) (by norm_num : (10 : ℝ) ≠ 0)]
    norm_num
  have huntried : Real.log ((9 : ℝ) / 10 / (1 - 9 / 10)) = Real.log 9 := by
    congr 1
    norm_num
  rw [hhalf, hfit, huntried]
  constructor
  · left
    simpa using le_of_lt nine_odds_threshold_example.1
  · constructor
    · simpa using nine_odds_threshold_example.2
    · exact Real.log_pos (by norm_num)

end DarkTower.AIF.CascadeBuild
