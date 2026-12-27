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

end DarkTower.AIF.CascadeBuild
