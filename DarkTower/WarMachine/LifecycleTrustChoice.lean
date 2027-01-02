import DarkTower.WarMachine.ChanceReading
import DarkTower.WarMachine.SituatedChancesChoiceCore
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import DarkTower.WarMachine.SituatedPlanFuel
import DarkTower.WarMachine.LifecycleReviewerTrust
import DarkTower.WarMachine.SituatedNextMove

/-!
The plan's typing channel and forecast use the same guarded trust on the
frozen starting table of words. The saved trust is the unguarded one.
An instruction fault closes fresh approvals on that version, while the
hole comparison still offers its existing attempts. This file does not
carry trust through a live click or perform the audit.
-/
namespace DarkTower.WarMachine.LifecycleTrustChoice

open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyHorizon PolicyRollout
open LifecycleHole (TypingVerdict TypingObservation Hole)
open LifecycleClick (Action ViewOn SavedOn)
open LifecycleFirstFit (Catalogue)
open LifecycleHoleRows (Row)
open LifecycleReviewerTable (Key Receipt seed)
open LifecycleReviewerTrust (agreement agreementMono)
open SituatedTypingChoice (Bits S O preference)
open scoped Classical
noncomputable section

local instance : Fintype TypingVerdict :=
  Fintype.ofEquiv Bool
    ⟨fun b => if b then .adequate else .inadequate, fun v => decide (v = .adequate),
      by intro b; cases b <;> rfl, by intro v; cases v <;> rfl⟩

/-- Provisional, claude-67 item 108: a fresh approval is taken at no less than 4/5. -/
def freshApprovalFloor : ℝ := 4/5

/-- Provisional, claude-67 item 116: the reviewer's trust gives a right word at most 14/25. -/
def faultMark : ℝ := 14/25

def instructionsFault : String := "the reviewer's instructions"

def guardPrecision : ℝ := Real.log (freshApprovalFloor / (1 - freshApprovalFloor)) / Real.log 9

def effective (z : ℝ) : ℝ := max guardPrecision z

theorem guardAtThreshold : agreement guardPrecision = freshApprovalFloor := by
  have lg : Real.log 9 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold agreement guardPrecision
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9),
    mul_div_cancel₀ _ lg, Real.exp_log (by norm_num [freshApprovalFloor])]
  norm_num [freshApprovalFloor]

theorem freshFloor (z : ℝ) : freshApprovalFloor ≤ agreement (effective z) :=
  guardAtThreshold ▸ agreementMono.monotone (le_max_left guardPrecision z)

theorem effectiveOne : effective 1 = 1 := by
  apply max_eq_right
  unfold guardPrecision
  apply (div_le_iff₀ (Real.log_pos (by norm_num))).2
  rw [one_mul]
  exact (Real.log_lt_log (by norm_num [freshApprovalFloor]) (by norm_num [freshApprovalFloor])).le

theorem agreementBounds (z : ℝ) : 0 ≤ agreement z ∧ agreement z ≤ 1 := by
  have p := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 9) z
  exact ⟨div_nonneg p.le (by positivity), (div_le_iff₀ (by positivity)).2 (by linarith)⟩

/-- Provisional, claude-67: use whole thousandths for the click's reading. -/
abbrev readingDenominator : ℕ := ChanceReading.denominator

/-- The guarded chance read by the click. Learning and the mark use exact trust. -/
def readAgreement (z : ℝ) : ℚ :=
  ChanceReading.down (agreement (effective z))

theorem readAgreementError (z : ℝ) :
    (readAgreement z : ℝ) ≤ agreement (effective z) ∧
      agreement (effective z) - (readAgreement z : ℝ) < 1 / readingDenominator := by
  have lower := Int.floor_le (agreement (effective z) * (readingDenominator : ℝ))
  have upper := Int.lt_floor_add_one (agreement (effective z) * (readingDenominator : ℝ))
  push_cast [readAgreement,ChanceReading.down]
  have d : 0 < (readingDenominator : ℝ) := by norm_num [ChanceReading.denominator,readingDenominator]
  constructor
  · exact (div_le_iff₀ d).mpr lower
  · apply (lt_div_iff₀ d).2
    rw [sub_mul,div_mul_cancel₀ _ d.ne']
    linarith only [upper]

theorem readAgreementBounds (z : ℝ) : (4/5 : ℚ) ≤ readAgreement z ∧ readAgreement z ≤ 1 := by
  have low : (800 : ℤ) ≤ ⌊agreement (effective z) * (readingDenominator : ℝ)⌋ := by
    apply Int.le_floor.mpr
    have q := freshFloor z
    norm_num [ChanceReading.denominator,readingDenominator,freshApprovalFloor] at q ⊢
    linarith
  have lowQ : (800 : ℚ) ≤ (⌊agreement (effective z) * (readingDenominator : ℝ)⌋ : ℤ) := by
    exact_mod_cast low
  constructor
  · unfold readAgreement ChanceReading.down
    norm_num only [ChanceReading.denominator,readingDenominator,Nat.cast_ofNat] at lowQ ⊢
    linarith
  · exact_mod_cast (readAgreementError z).1.trans (agreementBounds (effective z)).2

theorem readAgreementAtStart : readAgreement 1 = 9/10 := by
  norm_num [readAgreement,ChanceReading.down,effectiveOne,agreement,readingDenominator,ChanceReading.denominator]

theorem readAgreementAtGuard (z : ℝ) (low : z ≤ guardPrecision) : readAgreement z = 4/5 := by
  have exactGuard : effective z = guardPrecision := max_eq_left low
  norm_num [readAgreement,ChanceReading.down,exactGuard,guardAtThreshold,freshApprovalFloor,readingDenominator,ChanceReading.denominator]

def approval (z b : ℝ) : ℝ :=
  b * (readAgreement z : ℝ) + (1-b) * (1-(readAgreement z : ℝ))

theorem approvalBounds (z b : ℝ) (lo : 0 ≤ b) (hi : b ≤ 1) :
    0 ≤ approval z b ∧ approval z b ≤ 1 := by
  have h := readAgreementBounds z
  have a : (0 : ℝ) ≤ readAgreement z := by exact_mod_cast (by linarith [h.1] : (0 : ℚ) ≤ readAgreement z)
  have c : (readAgreement z : ℝ) ≤ 1 := by exact_mod_cast h.2
  unfold approval
  constructor <;> nlinarith [mul_nonneg lo a, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr c),
    mul_nonneg lo (sub_nonneg.mpr c), mul_nonneg (sub_nonneg.mpr hi) a]

def chance (z : ℝ) (b : ℚ) : ℝ :=
  approval z b * SituatedTypingChoice.Forecast.pass (1/2)

theorem chanceReads (z : ℝ) (b : ℚ) :
    chance z b = approval z b * SituatedTypingChoice.Forecast.pass (1/2) := rfl

theorem chanceBounds (z : ℝ) (b : ℚ) (lo : 0 ≤ b) (hi : b ≤ 1) :
    0 ≤ chance z b ∧ chance z b ≤ 1 := by
  have ⟨l,h⟩ := approvalBounds z (b : ℝ) (by exact_mod_cast lo) (by exact_mod_cast hi)
  rw [chanceReads,SituatedTypingChoice.Forecast.passing]
  norm_num
  constructor <;> linarith

theorem chanceToday (b : ℚ) :
    chance 1 b = SituatedTypingChoice.Forecast.chance 1 b (1/2) := by
  unfold chance approval SituatedTypingChoice.Forecast.chance
  rw [readAgreementAtStart,SituatedTypingChoice.Forecast.adequateValue]
  push_cast
  ring

/-- With the half prior and the symmetric word table, the posterior is the
read agreement for an approval and its complement for a refusal. -/
@[simp] def posteriorAt (p : ℚ) (v : TypingVerdict) : ℚ :=
  match v with
  | .adequate => p
  | .inadequate => 1 - p

def posterior (z : ℝ) (v : TypingVerdict) := posteriorAt (readAgreement z) v

theorem freshPosterior (z : ℝ) : posterior z .adequate = readAgreement z := rfl

theorem approvalReadsPosterior (z b : ℝ) :
    approval z b = b * (posterior z .adequate : ℝ) + (1-b) * (posterior z .inadequate : ℝ) := by
  simp [approval,posterior]

@[simp] def installAt (p : ℚ) (h : Hole) (o : TypingObservation) : Hole :=
  if LifecycleFirstStep.Defaults.provisional.threshold.value ≤ posteriorAt p o.verdict then
    { h with typing := .typed o.proposal }
  else h

def install (z : ℝ) (h : Hole) (o : TypingObservation) : Hole := installAt (readAgreement z) h o

theorem guardAccepts (z : ℝ) (h : Hole) (o : TypingObservation) (v : o.verdict = .adequate) :
    posterior z o.verdict = readAgreement z ∧ chance z (1/2) = 1/4 ∧
    install z h o = { h with typing := .typed o.proposal } := by
  refine ⟨by rw [v]; rfl,?_,?_⟩
  · rw [chanceReads, SituatedTypingChoice.Forecast.passing]
    unfold approval
    push_cast
    ring
  · have threshold : LifecycleFirstStep.Defaults.provisional.threshold.value ≤ readAgreement z :=
      (readAgreementBounds z).1
    simp [install,v,threshold]

theorem installToday (r : Row) (o : TypingObservation) :
    install 1 r.hole o = (LifecycleFirstFit.entryFor r o).after := by
  cases v : o.verdict
  · exact (guardAccepts 1 r.hole o v).2.2.trans (by simp [LifecycleFirstFit.entryFor,v])
  · norm_num [install,posterior,readAgreementAtStart,LifecycleFirstFit.entryFor,v,
      LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.threshold,show TypingVerdict.inadequate ≠ .adequate by decide]

/-- The guarded rational reading changes the belief written beside the
verdict. It keeps the legacy threshold decision for either verdict. -/
theorem installAtAgrees (p : ℚ) (bounds : (4/5 : ℚ) ≤ p ∧ p ≤ 1) (r : Row)
    (o : TypingObservation) : installAt p r.hole o = (LifecycleFirstFit.entryFor r o).after := by
  rw [← installToday,install]
  have yes : (4/5 : ℚ) ≤ p := bounds.1
  have no : ¬ (4/5 : ℚ) ≤ 1-p := by
    linarith [bounds.1]
  cases h : o.verdict <;> norm_num [h,yes,no,readAgreementAtStart,
    LifecycleFirstStep.Defaults.provisional,LifecycleTurn.Examples.threshold]

/-- The fields the writer keeps together when a typing verdict is accepted. -/
@[simp] def typingBreadcrumbAt (p : ℚ) (h : Hole) (o : TypingObservation) : LifecycleHole.TypingBreadcrumb :=
  ⟨h,o,1/2,posteriorAt p o.verdict,LifecycleFirstStep.Defaults.provisional.threshold,installAt p h o⟩

def typingBreadcrumb (z : ℝ) (h : Hole) (o : TypingObservation) :=
  typingBreadcrumbAt (readAgreement z) h o

theorem breadcrumbPosterior (z : ℝ) (h : Hole) (o : TypingObservation) :
    (typingBreadcrumb z h o).posteriorAdequate = posterior z o.verdict := rfl

theorem savedTypingBelief {V : Type} [Fintype V] [DecidableEq V]
    (s : SavedOn V) (z : ℝ) (h : Hole) (o : TypingObservation)
    (sameText : s.mission.rows.any (fun r => r.hole.id == h.id &&
        o.evidence.artifactRevision == r.hole.place.reading.contentHash) = true) :
    let t := {s with trail := s.trail ++ [.typing (typingBreadcrumb z h o)]}
    LifecycleClick.typingBelief t h.id = posterior z o.verdict := by
  have row : ∃ r ∈ s.mission.rows, r.hole.id = h.id ∧
      o.evidence.artifactRevision = r.hole.place.reading.contentHash := by simpa using sameText
  simp [LifecycleClick.typingBelief,typingBreadcrumb,List.reverse_append,row,posterior]

def reviewLawAt (p : ℚ) (bounds : (4/5 : ℚ) ≤ p ∧ p ≤ 1) : SituatedChancesChoice.ReviewLaw where
  adequate b := ⟨if b then (p : ℝ) else 1 - (p : ℝ), by
    have lower : (0 : ℝ) ≤ p := by
      exact_mod_cast (show (0 : ℚ) ≤ p from (by norm_num : (0 : ℚ) ≤ 4/5).trans bounds.1)
    have upper : (p : ℝ) ≤ 1 := by exact_mod_cast bounds.2
    cases b
    · change 0 ≤ 1 - (p : ℝ) ∧ 1 - (p : ℝ) ≤ 1
      exact ⟨sub_nonneg.mpr upper,by linarith⟩
    · exact ⟨lower,upper⟩⟩

private abbrev reviewLaw (z : ℝ) := reviewLawAt (readAgreement z) (readAgreementBounds z)

theorem reviewLawReads (z : ℝ) (b : Bool) (v : TypingVerdict) :
    (reviewLaw z).channel b v =
      (if b = decide (v = .adequate) then (readAgreement z : ℝ) else 1 - (readAgreement z : ℝ)) := by
  cases b <;> cases v <;>
    simp [reviewLaw,reviewLawAt,SituatedChancesChoice.ReviewLaw.channel,
      show TypingVerdict.inadequate ≠ .adequate by decide]

def verdict {I J : Type} (z : ℝ) (p : Partial I J) (h : Bits I) : Option TypingVerdict → ℝ :=
  match p.last with
  | none => noneDueMass
  | some i => dueMass ((reviewLaw z).channel (h i))

theorem verdictNonnegative {I J : Type} (z : ℝ) (p : Partial I J) (h : Bits I)
    (v : Option TypingVerdict) : 0 ≤ verdict z p h v := by
  cases last : p.last <;> simp only [verdict,last]
  · exact noneDueMass_nonneg _
  · exact dueMass_nonneg ((reviewLaw z).channelNonneg _) _

theorem verdictSum {I J : Type} (z : ℝ) (p : Partial I J) (h : Bits I) :
    ∑ v, verdict z p h v = 1 := by
  cases last : p.last with
  | none =>
    simp only [verdict,last]
    exact sum_noneDueMass
  | some i =>
    simp only [verdict,last,sum_dueMass,SituatedTypingChoice.sumVerdicts,
      SituatedChancesChoice.ReviewLaw.channel]
    ring

private theorem verdictAtStart {I J : Type} (p : Partial I J) (h : Bits I) :
    verdict 1 p h = SituatedTypingChoice.adequacy p h := by
  cases last : p.last with
  | none => simp [verdict,SituatedTypingChoice.adequacy,last]
  | some i =>
    simp only [verdict,SituatedTypingChoice.adequacy,last]
    congr 1
    funext v
    cases v <;> cases h i <;>
      norm_num [reviewLawReads,readAgreementAtStart,(SituatedTypingChoice.channelValues _).1,
        (SituatedTypingChoice.channelValues _).2,show TypingVerdict.inadequate ≠ .adequate by decide]

section Plan

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] {T : ℕ}

def likelihood (z : ℝ) (s : S V A Empty) (o : O V A Empty) : ℝ :=
  SituatedMissionTrial.Provisional.reader.situatedOpenA s o.1 *
    verdict z s.build.1 s.build.2.2 o.2

def readTrial (z : ℝ) (t : SituatedFitRow.ModelTrial V A T) :
    SituatedFitRow.ModelTrial V A T :=
  { t with gen := { t.gen with model := { t.gen.model with
      A := likelihood z
      A_nonneg := fun s o => mul_nonneg
        (SituatedMissionTrial.Provisional.reader.situatedOpenA_nonneg s o.1)
        (verdictNonnegative _ _ _ _)
      A_colsum := fun s => by
        rw [Fintype.sum_prod_type]
        simp only [likelihood, ← Finset.mul_sum, verdictSum, mul_one,
          Readers.situatedOpenA_sum] } } }

def forecast (z : ℝ) (c : ViewOn V) (s : SavedOn V)
    (owner : A → String) (yields : A → Finset V) : EndPrediction V A Empty :=
  let belief := fun i => SituatedHandOver.bound (LifecycleClick.typingBelief s (owner i))
  SituatedHandOver.predict (SituatedHandOver.attempts c s) s.mission.wantOf
    (SituatedHandOver.rate s) yields (fun i => chance z (belief i))
    (SituatedHandOver.rateBounds s)
    (fun i => chanceBounds _ _ (le_max_left _ _) (max_le (by norm_num) (min_le_left _ _)))
    (SituatedHandOver.context s owner)

omit [Fintype A] in
theorem forecastToday (c : ViewOn V) (s : SavedOn V)
    (owner : A → String) (yields : A → Finset V) :
    forecast 1 c s owner yields =
      SituatedHandOver.predict (SituatedHandOver.attempts c s) s.mission.wantOf
        (SituatedHandOver.rate s) yields (fun i => SituatedHandOver.requestChance s (owner i))
        (SituatedHandOver.rateBounds s) (fun _ => SituatedHandOver.requestBounds s _)
        (SituatedHandOver.context s owner) := by
  unfold forecast
  dsimp only
  simp only [chanceToday, SituatedHandOver.requestChance]

theorem readAtOne (s : SavedOn V) (q : EndPrediction V A Empty)
    (g : Finset A → Finset Empty → Prop) (ht : 2 ≤ T) :
    readTrial 1 (SituatedFitRow.buildTrial s q g ht) = SituatedFitRow.buildTrial s q g ht := by
  have eq : likelihood (V := V) (A := A) 1 =
      SituatedTypingChoice.likelihood SituatedMissionTrial.Provisional.reader := by
    funext s o
    simp [likelihood, verdictAtStart,
      SituatedTypingChoice.likelihood]
  simp [readTrial, SituatedFitRow.buildTrial, SituatedTypingChoice.extend, eq]

end Plan

section Ordinary
variable {V : Type} [Fintype V] [DecidableEq V] {T : ℕ}
    (c : ViewOn V) (fits : Catalogue V) (s : SavedOn V) (ht : 2 ≤ T)

def trial (z : ℝ) (rs : Finset String) :
    SituatedFitRow.ModelTrial V (SituatedMissionTrial.I fits) T ⊕
      SituatedFitRow.ModelTrial V (SituatedFitRow.Entry fits rs) T :=
  if rs = ∅ then .inl (readTrial z (SituatedMissionTrial.trial c fits s
    (forecast z c s (fun i => (fits.get i).1.rowId) (SituatedHandOver.yields fits s)) ht))
  else .inr (readTrial z (SituatedFitRow.buildTrial s
    (forecast z c s (SituatedFitRow.owner fits rs) (SituatedFitRow.yields fits s rs))
      (SituatedFitRow.allowed c fits s rs) ht))

def winners (z : ℝ) :=
  SituatedNextMove.winnersFor fits s ht (SituatedFitRow.requests c s)
    (trial c fits s ht z (SituatedFitRow.requests c s))

/-- The ordinary comparison uses the whole ordinary menu, with the live
tie order and hand-over continuation. Split entries need the split
forecaster to take a typing chance before this formula can apply to them. -/
def choose (z : ℝ) (_ordinary : SituatedNextMove.extra c s = []) : Action :=
  let work := (winners c fits s ht z).biUnion fun u =>
    match u with | none => ∅ | some a => {a}
  if LifecycleClick.delivered s then .done else
    (SituatedNextMove.first (SituatedNextMove.ordered c s) work).getD (SituatedNextMove.handOver c s)

theorem reads (z : ℝ) (rs : Finset String) (h : rs ≠ ∅) :
    winners c fits s ht z =
      SituatedNextMove.winnersFor fits s ht (SituatedFitRow.requests c s)
        (trial c fits s ht z (SituatedFitRow.requests c s)) ∧
    trial c fits s ht z rs = .inr (readTrial z (SituatedFitRow.buildTrial s
      (forecast z c s (SituatedFitRow.owner fits rs) (SituatedFitRow.yields fits s rs))
        (SituatedFitRow.allowed c fits s rs) ht)) := ⟨rfl, if_neg h⟩

theorem ordinaryAsToday (ordinary : SituatedNextMove.extra c s = [])
    (hand : SituatedFitRow.InHand c fits s) :
    choose c fits s ht 1 ordinary = SituatedNextMove.choose c fits s ht hand := by
  have same (rs : Finset String) :
      trial c fits s ht 1 rs = SituatedFitRow.trialFor c fits s rs ht := by
    by_cases empty : rs = ∅
    · simp only [trial, SituatedFitRow.trialFor, if_pos empty, forecastToday]
      have eq : SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht =
          SituatedFitRow.buildTrial s (SituatedHandOver.forecast c fits s)
            (SituatedMissionTrial.allowed c fits s) ht := rfl
      change Sum.inl (readTrial 1
        (SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht)) =
        Sum.inl (SituatedMissionTrial.trial c fits s (SituatedHandOver.forecast c fits s) ht)
      rw [eq, readAtOne]
    · simp only [trial, SituatedFitRow.trialFor, if_neg empty, forecastToday, readAtOne,
        SituatedFitRow.expanded, SituatedFitRow.prediction]
      have eq : (fun i => SituatedHandOver.requestChance s (SituatedFitRow.owner fits rs i)) =
          SituatedFitRow.chanceOf fits s rs := by
        funext i
        cases i <;> rfl
      apply congrArg Sum.inr
      apply congrArg (fun q => SituatedFitRow.buildTrial s q (SituatedFitRow.allowed c fits s rs) ht)
      have sameChance (x y : SituatedFitRow.Entry fits rs → ℝ) (equal : x = y)
          (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
          SituatedHandOver.predict (SituatedHandOver.attempts c s) s.mission.wantOf
            (SituatedHandOver.rate s) (SituatedFitRow.yields fits s rs) x
            (SituatedHandOver.rateBounds s) hx (SituatedHandOver.context s (SituatedFitRow.owner fits rs)) =
          SituatedHandOver.predict (SituatedHandOver.attempts c s) s.mission.wantOf
            (SituatedHandOver.rate s) (SituatedFitRow.yields fits s rs) y
            (SituatedHandOver.rateBounds s) hy (SituatedHandOver.context s (SituatedFitRow.owner fits rs)) := by
        subst y
        rfl
      exact sameChance _ _ eq _ _
  unfold choose winners SituatedNextMove.choose SituatedNextMove.additions
  rw [SituatedNextMove.ordinaryTrial c fits s ht hand ordinary, same]
  rfl

end Ordinary

section WholeChoice
variable {V : Type} [Fintype V] [DecidableEq V]
    (c : ViewOn V) (fits : Catalogue V) (s : SavedOn V) {T : ℕ} (ht : 2 ≤ T)

/-- Split questions still use the fresh half prior. Only the chances of the
ordinary entries and the reviewer likelihood change with this table. -/
def wholeChances (z : ℝ) : SituatedChancesChoice.Chances fits :=
  let current := SituatedChancesChoice.today fits s
  let row i := SituatedHandOver.bound (LifecycleClick.typingBelief s i)
  { current with
    request := fun i => ⟨chance z (row i), chanceBounds z _ (le_max_left _ _)
      (max_le (by norm_num) (min_le_left _ _))⟩
    typing := fun i => ⟨chance z (row (fits.get i).1.rowId), chanceBounds z _ (le_max_left _ _)
      (max_le (by norm_num) (min_le_left _ _))⟩
    review := if z = 1 then none else some (reviewLaw z) }

theorem wholeChancesToday :
    wholeChances fits s 1 = SituatedChancesChoice.today fits s := by
  apply SituatedChancesChoice.Chances.ext
  · funext i
    exact Subtype.ext (chanceToday _)
  · funext i
    exact Subtype.ext (chanceToday _)
  · rfl
  · rfl
  · simp [wholeChances,SituatedChancesChoice.today]

def wholeChoose (z : ℝ) : Action :=
  SituatedChancesChoice.choose c fits s (wholeChances fits s z) ht

/-- At the starting trust the complete layer comparison chooses today's
move, including when a split question or review is on offer. -/
theorem asToday (hand : SituatedFitRow.InHand c fits s) :
    wholeChoose c fits s ht 1 = SituatedNextMove.choose c fits s ht hand := by
  rw [wholeChoose,wholeChancesToday]
  exact (SituatedChancesChoice.asToday c fits s ht hand).2.2.2

end WholeChoice

structure ReviewerVersion where
  reviewer : String
  instructionsHash : String
  deriving DecidableEq

structure TrustRecord where
  table : LifecycleReviewerTrust.Table
  receipts : List Receipt
  named : Bool

def initial : TrustRecord := ⟨LifecycleReviewerTrust.initial LifecycleReviewerTrust.provisional, [], false⟩

def learned (r : TrustRecord) : ℝ :=
  LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional r.table.rate

/-- The fault test reads exact, unguarded agreement. -/
def atMark (z : ℝ) : Bool := decide (agreement z ≤ faultMark)

theorem atMarkExact (z : ℝ) : atMark z = true ↔ agreement z ≤ faultMark := by
  simp [atMark]

/-- Only the receipts for the selected reviewer and instruction version are
passed here. Keep the receipt that reaches the mark with the earlier checks. -/
private def observe (r : TrustRecord) (a : Receipt) : TrustRecord :=
  if r.named = true ∨ a.id ∈ r.table.seen then r else
    let table := LifecycleReviewerTrust.update LifecycleReviewerTrust.provisional seed r.table a
    ⟨table, r.receipts ++ [a],
      atMark (LifecycleReviewerTrust.precision LifecycleReviewerTrust.provisional table.rate)⟩

theorem observeMark (r : TrustRecord) (a : Receipt) (opened : r.named = false)
    (fresh : a.id ∉ r.table.seen) :
    (observe r a).named = true ↔ agreement (learned (observe r a)) ≤ faultMark := by
  simp [observe,learned,opened,fresh,atMarkExact]

abbrev Book := ReviewerVersion → TrustRecord

def emptyBook : Book := fun _ => initial

private def putCheck (b : Book) (k : ReviewerVersion) (a : Receipt) : Book :=
  Function.update b k (observe (b k) a)

private theorem keepOther (b : Book) (k l : ReviewerVersion) (a : Receipt) (h : l ≠ k) :
    putCheck b k a l = b l := by simp [putCheck, h]

/-- The caller supplies the audit schedule fixed before the verdicts.
Both learning entries retain this schedule and the keys used so far. -/
structure LearningRecord where
  scheduled : Finset Key
  audit : LifecycleReviewerTable.Table
  book : Book
  trustSeen : Finset Key

def startLearning (scheduled : Finset Key) : LearningRecord :=
  ⟨scheduled, LifecycleReviewerTable.initial, emptyBook, ∅⟩

inductive LearningRefusal where
  | usedForAudit
  | usedForTrust
  | scheduledForAudit
  | outsideAuditSchedule
  deriving DecidableEq

/-- An audit can use a scheduled key that ordinary work has not used. -/
def acceptedAudit (s : LearningRecord) (a : Receipt) : Except LearningRefusal LearningRecord :=
  if a.id ∈ s.trustSeen then .error .usedForTrust
  else if a.id ∈ s.scheduled then .ok { s with audit := LifecycleReviewerTable.update s.audit a }
  else .error .outsideAuditSchedule

/-- Ordinary work leaves scheduled keys to the audit, including keys
that have yet to be audited. A repeated key or a named version adds no evidence. -/
def recordCheck (s : LearningRecord) (k : ReviewerVersion) (a : Receipt) :
    Except LearningRefusal LearningRecord :=
  if a.id ∈ s.audit.seen then .error .usedForAudit
  else if a.id ∈ s.scheduled then .error .scheduledForAudit
  else if (s.book k).named = true ∨ a.id ∈ s.trustSeen then .ok s
  else .ok { s with book := putCheck s.book k a, trustSeen := insert a.id s.trustSeen }

def LearningRecord.Valid (s : LearningRecord) : Prop :=
  s.audit.seen ⊆ s.scheduled ∧ Disjoint s.scheduled s.trustSeen ∧
    ∀ k, (s.book k).table.seen ⊆ s.trustSeen

theorem startsValid (scheduled : Finset Key) : (startLearning scheduled).Valid := by
  simp [startLearning,LearningRecord.Valid,LifecycleReviewerTable.initial,emptyBook,initial,
    LifecycleReviewerTrust.initial]

private theorem auditSeen (t : LifecycleReviewerTable.Table) (a : Receipt) :
    (LifecycleReviewerTable.update t a).seen = insert a.id t.seen := by
  by_cases h : a.id ∈ t.seen <;> simp [LifecycleReviewerTable.update,h,Finset.insert_eq_of_mem]

private theorem observeSeen (r : TrustRecord) (a : Receipt) :
    (observe r a).table.seen ⊆ insert a.id r.table.seen := by
  unfold observe
  split
  · exact Finset.subset_insert _ _
  · rename_i h
    have unseen : a.id ∉ r.table.seen := fun e => h (.inr e)
    simp [LifecycleReviewerTrust.update,unseen]

theorem auditPreserves {s t : LearningRecord} (ok : s.Valid) (a : Receipt)
    (accepted : acceptedAudit s a = .ok t) : t.Valid := by
  unfold acceptedAudit at accepted
  split at accepted
  · contradiction
  · split at accepted
    · rename_i scheduled
      cases accepted
      refine ⟨?_,ok.2⟩
      rw [auditSeen,Finset.insert_subset_iff]
      exact ⟨scheduled,ok.1⟩
    · contradiction

theorem checkPreserves {s t : LearningRecord} (ok : s.Valid) (k : ReviewerVersion)
    (a : Receipt) (accepted : recordCheck s k a = .ok t) : t.Valid := by
  unfold recordCheck at accepted
  split at accepted
  · contradiction
  · split at accepted
    · contradiction
    · rename_i unscheduled
      split at accepted
      · cases accepted; exact ok
      · cases accepted
        refine ⟨ok.1,?_,?_⟩
        · rw [Finset.disjoint_insert_right]
          exact ⟨unscheduled,ok.2.1⟩
        · intro l
          change (putCheck s.book k a l).table.seen ⊆ insert a.id s.trustSeen
          by_cases same : l = k
          · subst l
            rw [show putCheck s.book k a k = observe (s.book k) a by simp [putCheck]]
            exact (observeSeen _ _).trans (Finset.insert_subset_insert _ (ok.2.2 k))
          · rw [keepOther s.book k l a same]
            exact (ok.2.2 l).trans (Finset.subset_insert _ _)

inductive LearningCall where
  | audit (receipt : Receipt)
  | trust (version : ReviewerVersion) (receipt : Receipt)

def learn (s : LearningRecord) (call : LearningCall) : Except LearningRefusal LearningRecord :=
  match call with
  | .audit a => acceptedAudit s a
  | .trust k a => recordCheck s k a

def learnStep (s : LearningRecord) (call : LearningCall) : LearningRecord :=
  match learn s call with
  | .ok t => t
  | .error _ => s

def learnAll (s : LearningRecord) (calls : List LearningCall) : LearningRecord :=
  calls.foldl learnStep s

/-- A saved judgment teaches the version recorded when it was made. -/
def savedReviewCall (version : Option ReviewerVersion) (receipt : Receipt) : Option LearningCall :=
  version.map fun k => .trust k receipt

def learnSavedReview (s : LearningRecord) (version : Option ReviewerVersion)
    (receipt : Receipt) : LearningRecord :=
  (savedReviewCall version receipt).elim s (learnStep s)

/-- Only the pair stored on the original typing may identify the reviewer.
An old entry without the pair cannot teach either learner. -/
def versionAt {V : Type} [Fintype V] [DecidableEq V] (s : SavedOn V) (a : Receipt) : Option ReviewerVersion := do
  let some (.typing b _ _ _ _ _ (some (seat, hash))) := s.trail[a.id.place]? | none
  guard (seat = b.observation.evidence.judge ∧ seat = a.judgment.judge)
  return ⟨seat,hash⟩

def versionedCall {V : Type} [Fintype V] [DecidableEq V] (scheduled : Finset Key) (s : SavedOn V) (a : Receipt) :
    Option LearningCall := do
  let k ← versionAt s a
  return if a.id ∈ scheduled then .audit a else .trust k a

theorem versionlessDropped {V : Type} [Fintype V] [DecidableEq V] (scheduled : Finset Key) (s : SavedOn V) (a : Receipt)
    (missing : versionAt s a = none) : versionedCall scheduled s a = none := by
  simp [versionedCall, missing]

theorem learnStepSchedule (s : LearningRecord) (call : LearningCall) :
    (learnStep s call).scheduled = s.scheduled := by
  cases call <;> simp only [learnStep,learn,acceptedAudit,recordCheck] <;> split_ifs <;> rfl

theorem learnAllSchedule (s : LearningRecord) (calls : List LearningCall) :
    (learnAll s calls).scheduled = s.scheduled := by
  induction calls generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [learnAll, List.foldl_cons, ← learnAll, ih, learnStepSchedule]

theorem missingReviewer (s : LearningRecord) (receipt : Receipt) :
    learnSavedReview s none receipt = s := rfl

theorem differentSeats (a b : ReviewerVersion) (h : a.reviewer ≠ b.reviewer) : a ≠ b :=
  fun eq => h (congrArg ReviewerVersion.reviewer eq)

theorem learnStepValid (s : LearningRecord) (call : LearningCall) (ok : s.Valid) :
    (learnStep s call).Valid := by
  unfold learnStep
  cases h : learn s call with
  | error _ => exact ok
  | ok t =>
    cases call with
    | audit a => exact auditPreserves ok a h
    | trust k a => exact checkPreserves ok k a h

theorem learnAllValid (s : LearningRecord) (calls : List LearningCall) (ok : s.Valid) :
    (learnAll s calls).Valid := by
  induction calls generalizing s with
  | nil => exact ok
  | cons a xs ih => exact ih _ (learnStepValid s a ok)

theorem usedApart (scheduled : Finset Key) (calls : List LearningCall) (k : ReviewerVersion) :
    let s := learnAll (startLearning scheduled) calls
    Disjoint s.audit.seen s.trustSeen ∧ Disjoint s.audit.seen (s.book k).table.seen := by
  let s := learnAll (startLearning scheduled) calls
  obtain ⟨audit, reserved, trust⟩ := learnAllValid (startLearning scheduled) calls (startsValid scheduled)
  have separate := Finset.disjoint_left.mpr
    (fun x ha ht => (Finset.disjoint_left.mp reserved) (audit ha) ht)
  exact ⟨separate,Finset.disjoint_left.mpr (fun x ha ht =>
    (Finset.disjoint_left.mp separate) ha (trust k ht))⟩

theorem learnStepRetains (s : LearningRecord) (call : LearningCall) :
    s.audit.seen ⊆ (learnStep s call).audit.seen ∧
      s.trustSeen ⊆ (learnStep s call).trustSeen := by
  cases call with
  | audit a =>
    by_cases trust : a.id ∈ s.trustSeen
    · simp [learnStep,learn,acceptedAudit,trust]
    · by_cases scheduled : a.id ∈ s.scheduled
      · simp [learnStep,learn,acceptedAudit,trust,scheduled,auditSeen,Finset.subset_insert]
      · simp [learnStep,learn,acceptedAudit,trust,scheduled]
  | trust k a =>
    by_cases audit : a.id ∈ s.audit.seen
    · simp [learnStep,learn,recordCheck,audit]
    · by_cases scheduled : a.id ∈ s.scheduled
      · simp [learnStep,learn,recordCheck,audit,scheduled]
      · by_cases repeatKey : (s.book k).named = true ∨ a.id ∈ s.trustSeen
        · simp [learnStep,learn,recordCheck,audit,scheduled,repeatKey]
        · simp [learnStep,learn,recordCheck,audit,scheduled,repeatKey,Finset.subset_insert]

theorem learnAllRetains (s : LearningRecord) (calls : List LearningCall) :
    s.audit.seen ⊆ (learnAll s calls).audit.seen ∧
      s.trustSeen ⊆ (learnAll s calls).trustSeen := by
  induction calls generalizing s with
  | nil => exact ⟨Finset.Subset.rfl,Finset.Subset.rfl⟩
  | cons a xs ih =>
    exact ⟨(learnStepRetains s a).1.trans (ih (learnStep s a)).1,
      (learnStepRetains s a).2.trans (ih (learnStep s a)).2⟩

private def spent (s : LearningRecord) : LearningCall → Prop
  | .audit a => a.id ∈ s.trustSeen ∨ a.id ∉ s.scheduled ∨ a.id ∈ s.audit.seen
  | .trust k a => a.id ∈ s.audit.seen ∨ a.id ∈ s.scheduled ∨
      (s.book k).named = true ∨ a.id ∈ s.trustSeen

private theorem namedKeeps (s : LearningRecord) (call : LearningCall) (k : ReviewerVersion)
    (marked : (s.book k).named = true) : ((learnStep s call).book k).named = true := by
  cases call with
  | audit a =>
    simp only [learnStep,learn,acceptedAudit]
    split_ifs <;> exact marked
  | trust l a =>
    by_cases same : l = k
    · subst l
      simp [learnStep,learn,recordCheck,marked]
      split_ifs <;> exact marked
    · simp only [learnStep,learn,recordCheck]
      split_ifs <;> first
      | exact marked
      | change (putCheck s.book l a k).named = true
        rw [keepOther _ _ _ _ (Ne.symm same)]
        exact marked

private theorem spentKeeps (s : LearningRecord) (call used : LearningCall)
    (h : spent s used) : spent (learnStep s call) used := by
  have keep := learnStepRetains s call
  cases used with
  | audit a =>
    rcases h with h | h | h
    · exact .inl (keep.2 h)
    · exact .inr (.inl (by rw [learnStepSchedule]; exact h))
    · exact .inr (.inr (keep.1 h))
  | trust k a =>
    rcases h with h | h | h | h
    · exact .inl (keep.1 h)
    · exact .inr (.inl (by rw [learnStepSchedule]; exact h))
    · exact .inr (.inr (.inl (namedKeeps s call k h)))
    · exact .inr (.inr (.inr (keep.2 h)))

private theorem stepSpends (s : LearningRecord) (call : LearningCall) :
    spent (learnStep s call) call := by
  cases call with
  | audit a =>
    simp only [learnStep,learn,acceptedAudit]
    split_ifs with h g
    · exact .inl h
    · exact .inr (.inr (by simp [auditSeen]))
    · exact .inr (.inl g)
  | trust k a =>
    simp only [learnStep,learn,recordCheck]
    split_ifs with h g used
    · exact .inl h
    · exact .inr (.inl g)
    · exact .inr (.inr used)
    · exact .inr (.inr (.inr (Finset.mem_insert_self _ _)))

private theorem spentQuiet (s : LearningRecord) (call : LearningCall)
    (h : spent s call) : learnStep s call = s := by
  cases call with
  | audit a =>
    rcases h with h | h | h
    · simp [learnStep,learn,acceptedAudit,h]
    · simp [learnStep,learn,acceptedAudit,h]; split_ifs <;> rfl
    · simp [learnStep,learn,acceptedAudit,LifecycleReviewerTable.update,h]
      split_ifs <;> rfl
  | trust k a =>
    rcases h with h | h | h | h <;> simp [learnStep,learn,recordCheck,h] <;> split_ifs <;> rfl

theorem learnAllOnce (s : LearningRecord) (calls : List LearningCall) :
    learnAll (learnAll s calls) calls = learnAll s calls := by
  have keep (s : LearningRecord) (calls : List LearningCall) (u : LearningCall)
      (h : spent s u) : spent (learnAll s calls) u := by
    induction calls generalizing s with
    | nil => exact h
    | cons c cs ih => exact ih _ (spentKeeps s c u h)
  have spentAll (s : LearningRecord) (calls : List LearningCall) :
      ∀ c ∈ calls, spent (learnAll s calls) c := by
    induction calls generalizing s with
    | nil => simp
    | cons c cs ih =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · change spent (learnAll (learnStep s d) cs) d
        exact keep _ _ _ (stepSpends s d)
      · exact ih _ d hd
  have quiet (s : LearningRecord) (calls : List LearningCall)
      (h : ∀ c ∈ calls, spent s c) : learnAll s calls = s := by
    induction calls with
    | nil => rfl
    | cons c cs ih =>
      rw [learnAll, List.foldl_cons, spentQuiet s c (h c List.mem_cons_self), ← learnAll]
      exact ih fun d hd => h d (List.mem_cons_of_mem _ hd)
  exact quiet _ _ (spentAll s calls)

theorem usedApartAcross (scheduled : Finset Key) (earlier later : List LearningCall) (k : ReviewerVersion) :
    let early := learnAll (startLearning scheduled) earlier
    let late := learnAll (startLearning scheduled) (earlier ++ later)
    Disjoint early.audit.seen late.trustSeen ∧ Disjoint late.audit.seen early.trustSeen := by
  dsimp only
  have separate := (usedApart scheduled (earlier ++ later) k).1
  have endState : learnAll (startLearning scheduled) (earlier ++ later) =
      learnAll (learnAll (startLearning scheduled) earlier) later := by simp [learnAll]
  have keep := learnAllRetains (learnAll (startLearning scheduled) earlier) later
  rw [← endState] at keep
  exact ⟨Finset.disjoint_left.mpr (fun _ ha ht => (Finset.disjoint_left.mp separate) (keep.1 ha) ht),
    Finset.disjoint_left.mpr (fun _ ha ht => (Finset.disjoint_left.mp separate) ha (keep.2 ht))⟩

/-- Refusal and a named version leave the existing book entry untouched. -/
theorem namedStep (s : LearningRecord) (k : ReviewerVersion) (a : Receipt)
    (h : (s.book k).named = true) : learnStep s (.trust k a) = s := by
  by_cases audit : a.id ∈ s.audit.seen
  · simp [learnStep,learn,recordCheck,audit]
  · by_cases scheduled : a.id ∈ s.scheduled
    · simp [learnStep,learn,recordCheck,audit,scheduled]
    · simp [learnStep,learn,recordCheck,audit,scheduled,h]

theorem otherVersionUnchanged (s : LearningRecord) (k l : ReviewerVersion) (a : Receipt)
    (different : l ≠ k) : (learnStep s (.trust k a)).book l = s.book l := by
  by_cases audit : a.id ∈ s.audit.seen
  · simp [learnStep,learn,recordCheck,audit]
  · by_cases scheduled : a.id ∈ s.scheduled
    · simp [learnStep,learn,recordCheck,audit,scheduled]
    · by_cases duplicate : (s.book k).named = true ∨ a.id ∈ s.trustSeen
      · simp [learnStep,learn,recordCheck,audit,scheduled,duplicate]
      · simp [learnStep,learn,recordCheck,audit,scheduled,duplicate,keepOther s.book k l a different]

theorem newInstructions (s : LearningRecord) (k l : ReviewerVersion) (a : Receipt)
    (changed : l.instructionsHash ≠ k.instructionsHash) (fresh : s.book l = initial) :
    (learnStep s (.trust k a)).book l = initial :=
  (otherVersionUnchanged s k l a (fun eq => changed (congrArg ReviewerVersion.instructionsHash eq))).trans fresh

theorem frozenBeforeAudit (calls : List LearningCall) :
    (learnAll (startLearning ∅) calls).audit = LifecycleReviewerTable.initial := by
  have step (s : LearningRecord) (a : LearningCall) (h : s.scheduled = ∅) :
      (learnStep s a).scheduled = ∅ ∧ (learnStep s a).audit = s.audit := by
    cases a with
    | audit receipt =>
      by_cases trust : receipt.id ∈ s.trustSeen
      · simp [learnStep,learn,acceptedAudit,trust,h]
      · simp [learnStep,learn,acceptedAudit,trust,h]
    | trust k receipt =>
      by_cases audit : receipt.id ∈ s.audit.seen
      · simp [learnStep,learn,recordCheck,audit,h]
      · by_cases repeatKey : (s.book k).named = true ∨ receipt.id ∈ s.trustSeen
        · simp [learnStep,learn,recordCheck,audit,h,repeatKey]
        · simp [learnStep,learn,recordCheck,audit,h,repeatKey]
  have keep (s : LearningRecord) (h : s.scheduled = ∅) :
      (learnAll s calls).audit = s.audit := by
    induction calls generalizing s with
    | nil => rfl
    | cons a xs ih =>
      change (learnAll (learnStep s a) xs).audit = s.audit
      rw [ih _ (step s a h).1,(step s a h).2]
  exact keep _ rfl

/-- The same receipt submitted to the two entries in either order. -/
theorem constructedOverlap (k : ReviewerVersion) (a : Receipt) :
    acceptedAudit (learnAll (startLearning ∅) [.trust k a]) a = .error .usedForTrust ∧
    recordCheck (learnAll (startLearning {a.id}) [.audit a]) k a = .error .usedForAudit ∧
    recordCheck (startLearning {a.id}) k a = .error .scheduledForAudit := by
  simp [learnAll,learnStep,learn,startLearning,acceptedAudit,recordCheck,emptyBook,initial,
    LifecycleReviewerTable.initial,auditSeen]

def installs (r : TrustRecord) (h : Hole) (o : TypingObservation) : Hole :=
  if r.named then h else install (learned r) h o

theorem refusesFresh (r : TrustRecord) (h : Hole) (o : TypingObservation) (named : r.named = true) :
    installs r h o = h := by simp [installs, named]

section FaultMenu
variable {V : Type} [Fintype V] [DecidableEq V] (c : ViewOn V) (s : SavedOn V)

/-- Keep the offered writes when a fresh approval from this version is unavailable. -/
def writeMenu : Finset Action :=
  (LifecycleClick.actions c s).filter fun a => ∃ i, a = .writePattern i

/-- None is hand-over to the existing hole comparison. -/
def withoutTyping : Finset (Option Action) :=
  insert none (((SituatedNextMove.holeMenu c s) ∪ writeMenu c s).image some)

theorem nonemptyMenu : (withoutTyping c s).Nonempty := ⟨none, by simp [withoutTyping]⟩

theorem stillStop : some Action.stop ∈ withoutTyping c s := by
  simp [withoutTyping, SituatedNextMove.idle]

theorem stillAttempt (i : String) :
    some (.attemptFill i) ∈ withoutTyping c s ↔ .attemptFill i ∈ LifecycleClick.actions c s := by
  simp [withoutTyping, SituatedNextMove.holeMenu, writeMenu]

theorem stillWrite (i : String) :
    some (.writePattern i) ∈ withoutTyping c s ↔ .writePattern i ∈ LifecycleClick.actions c s := by
  simp [withoutTyping, SituatedNextMove.holeMenu, writeMenu]

theorem ordinaryWrites (noApprovalMoves : ¬ ∃ a ∈ LifecycleClick.actions c s,
    (∃ i, a = .fitRow i) ∨ ∃ i k, a = .typeHole i k) :
    writeMenu c s = SituatedNextMove.writes c s := by
  exact (if_neg noApprovalMoves).symm

inductive Ending where
  | delivered
  | attempt (row : String)
  | write (row : String)
  | stop
  | fault (name : String)
  deriving DecidableEq

private def writeOrStop : Ending :=
  match SituatedNextMove.first (SituatedNextMove.ordered c s) (writeMenu c s) with
  | some (.writePattern i) => .write i
  | _ => if ∃ i, .attemptFill i ∈ LifecycleClick.actions c s then .stop
    else .fault instructionsFault

/-- Keep the live hole scores and move order. If the hole chooser stops,
try an offered write in that same order. Report the instruction fault
when no attempt or write is offered. -/
def afterMark : Ending :=
  if LifecycleClick.delivered s then .delivered else
  match SituatedNextMove.first (SituatedNextMove.ordered c s) (SituatedNextMove.holeTies c s) with
  | some (.attemptFill i) => .attempt i
  | _ => writeOrStop c s

private theorem writeOrFault :
    writeOrStop c s = .fault instructionsFault ↔
      (∀ i, .attemptFill i ∉ LifecycleClick.actions c s) ∧
      (∀ i, .writePattern i ∉ LifecycleClick.actions c s) := by
  cases h : SituatedNextMove.first (SituatedNextMove.ordered c s) (writeMenu c s) with
  | none =>
    have noWrite (i : String) (m : .writePattern i ∈ LifecycleClick.actions c s) : False := by
      have ordered := SituatedNextMove.covers c s m (by simp)
      exact SituatedNextMove.firstMiss h ordered (by simp [writeMenu,m])
    by_cases attempts : ∃ i, .attemptFill i ∈ LifecycleClick.actions c s
    · rw [writeOrStop,h,if_pos attempts]
      obtain ⟨i,hi⟩ := attempts
      constructor
      · intro eq
        cases eq
      · intro no
        exact (no.1 i hi).elim
    · rw [writeOrStop,h,if_neg attempts]
      exact ⟨fun _ => ⟨fun i hi => attempts ⟨i,hi⟩,noWrite⟩,fun _ => rfl⟩
  | some a =>
    obtain ⟨i,rfl⟩ := (Finset.mem_filter.mp (SituatedNextMove.member h)).2
    have mem := (Finset.mem_filter.mp (SituatedNextMove.member h)).1
    rw [writeOrStop,h]
    constructor
    · intro eq
      cases eq
    · intro no
      exact (no.2 i mem).elim

theorem faultIff (openMission : LifecycleClick.delivered s = false) :
    afterMark c s = .fault instructionsFault ↔
      (∀ i, .attemptFill i ∉ LifecycleClick.actions c s) ∧
      (∀ i, .writePattern i ∉ LifecycleClick.actions c s) := by
  simp only [afterMark,openMission,Bool.false_eq_true,if_false]
  split
  · rename_i i h
    have mem := SituatedNextMove.member h
    have hole : Action.attemptFill i ∈ SituatedNextMove.holeMenu c s := by
      unfold SituatedNextMove.holeTies at mem
      obtain ⟨a, _, eq⟩ := Finset.mem_image.mp mem
      exact eq ▸ a.property
    constructor
    · intro eq
      cases eq
    · intro no
      exact (no.1 i ((Finset.mem_filter.mp hole).1)).elim
  · exact writeOrFault c s

theorem noAttemptFault (openMission : LifecycleClick.delivered s = false)
    (none : ∀ i, .attemptFill i ∉ LifecycleClick.actions c s)
    (noWrite : ∀ i, .writePattern i ∉ LifecycleClick.actions c s) :
    afterMark c s = .fault instructionsFault :=
  (faultIff c s openMission).mpr ⟨none,noWrite⟩

theorem writeSelected (i : String)
    (openMission : LifecycleClick.delivered s = false)
    (noAttempt : ∀ j, .attemptFill j ∉ LifecycleClick.actions c s)
    (firstWrite : SituatedNextMove.first (SituatedNextMove.ordered c s) (writeMenu c s) =
      some (.writePattern i)) :
    afterMark c s = .write i := by
  simp only [afterMark,openMission,Bool.false_eq_true,if_false]
  split
  · rename_i j h
    have mem := SituatedNextMove.member h
    unfold SituatedNextMove.holeTies at mem
    obtain ⟨a, _, eq⟩ := Finset.mem_image.mp mem
    have hole : Action.attemptFill j ∈ SituatedNextMove.holeMenu c s := eq ▸ a.property
    exact (noAttempt j ((Finset.mem_filter.mp hole).1)).elim
  · simp [writeOrStop,firstWrite]

theorem noTypedFault (openMission : LifecycleClick.delivered s = false)
    (untyped : ∀ r ∈ s.mission.rows, r.hole.typing = .untyped)
    (noWrite : ∀ i, .writePattern i ∉ LifecycleClick.actions c s) :
    afterMark c s = .fault instructionsFault := by
  refine noAttemptFault c s openMission ?_ noWrite
  intro i h
  simp only [LifecycleClick.actions, LifecycleClick.menu, Finset.mem_insert,
    List.mem_toFinset, List.mem_flatMap, reduceCtorEq, false_or] at h
  obtain ⟨r, hr, h⟩ := h
  have noFill : ¬ LifecycleClick.canFill s r r.hole.id := by
    intro fill
    obtain ⟨q, typed⟩ := fill.2.2.2.1
    rw [untyped r hr] at typed
    cases typed
  by_cases done : LifecycleClick.settled s r
  · simp [done] at h
  · by_cases can : LifecycleHoleWork.CanWork s.mission.rows r (.typeHole r.hole.id "")
    · simp [done, can, noFill] at h
    · simp [done, can, noFill] at h

/-- A successful supply consumes the write question on this row and text. -/
theorem supplyConsumesWrite (i : String) (moves : List (LifecycleClick.MoveFor V))
    (made : LifecycleClick.additions c s i moves ≠ []) :
    LifecycleClick.needsWrite i c.textHash
      (LifecycleClick.apply c s (.writePattern i) (.supply moves)).trail.reverse = false := by
  by_cases copies : LifecycleClick.copies c moves = []
  all_goals simp [LifecycleClick.apply,LifecycleClick.supplyTrail,made,copies,
    LifecycleClick.needsWrite]

theorem suppliedWriteNotOffered (i : String) (moves : List (LifecycleClick.MoveFor V))
    (made : LifecycleClick.additions c s i moves ≠ []) :
    .writePattern i ∉ LifecycleClick.actions c (LifecycleClick.apply c s (.writePattern i) (.supply moves)) := by
  let t := LifecycleClick.apply c s (.writePattern i) (.supply moves)
  intro h
  change .writePattern i ∈ LifecycleClick.actions c t at h
  simp only [LifecycleClick.actions,LifecycleClick.menu,Finset.mem_insert,List.mem_toFinset,
    List.mem_flatMap,reduceCtorEq,false_or] at h
  obtain ⟨r, _, h⟩ := h
  by_cases settled : LifecycleClick.settled t r
  · simp [settled] at h
  · by_cases work : LifecycleHoleWork.CanWork t.mission.rows r (.typeHole r.hole.id "")
    · have offered : .writePattern i ∈ LifecycleClick.offer c t r := by
        by_cases fill : LifecycleClick.canFill t r r.hole.id
        · simpa only [if_neg settled,if_pos work,if_pos fill,List.mem_append,
            List.mem_singleton,reduceCtorEq,or_false] using h
        · simpa only [if_neg settled,if_pos work,if_neg fill,List.append_nil] using h
      obtain ⟨eq,_,need,_⟩ := (LifecycleClick.offersWriting c t r i).mp offered
      rw [← eq,supplyConsumesWrite c s i moves made] at need
      contradiction
    · by_cases fill : LifecycleClick.canFill t r r.hole.id <;> simp [settled,work,fill] at h

/-- After the mark, use the existing hole comparison and name the fault at return. -/
def compare (r : TrustRecord) (planChoice : Action) : Action ⊕ Ending :=
  if LifecycleClick.delivered s then .inl .done
  else if r.named then .inr (afterMark c s) else .inl planChoice

theorem markedChoice (r : TrustRecord) (planChoice : Action) (named : r.named = true)
    (openMission : LifecycleClick.delivered s = false) :
    compare c s r planChoice = .inr (afterMark c s) := by
  simp [compare,named,openMission]

theorem deliveredChoice (r : TrustRecord) (planChoice : Action)
    (done : LifecycleClick.delivered s = true) :
    compare c s r planChoice = .inl .done := by simp [compare,done]

/-- At the allowance boundary keep the ordinary attempt and return, including
its ties and reasons. A pending write explains an ordinary return here. -/
def namedAtAllowance : SituatedPlanFuel.Exit ⊕ String :=
  match SituatedPlanFuel.exit c s with
  | .attempt id ties => .inl (.attempt id ties)
  | .returned rows => if (writeMenu c s).Nonempty then .inl (.returned rows)
    else .inr instructionsFault

theorem namedAllowanceAttempt (i : String) (ties : List Action)
    (h : SituatedPlanFuel.exit c s = .attempt i ties) :
    namedAtAllowance c s = .inl (.attempt i ties) := by simp [namedAtAllowance,h]

theorem namedAllowanceWrite (row : String)
    (ended : SituatedPlanFuel.exit c s = .returned (SituatedMove.reasons s))
    (offered : .writePattern row ∈ LifecycleClick.actions c s) :
    namedAtAllowance c s = .inl (.returned (SituatedMove.reasons s)) := by
  have work : (writeMenu c s).Nonempty := ⟨.writePattern row,by simp [writeMenu,offered]⟩
  simp [namedAtAllowance,ended,work]

theorem namedAllowanceFault (ended : SituatedPlanFuel.exit c s = .returned (SituatedMove.reasons s))
    (noWrite : writeMenu c s = ∅) :
    namedAtAllowance c s = .inr instructionsFault := by
  simp [namedAtAllowance,ended,noWrite]

/-- Read the active reviewer and instruction version from the shared record. -/
def joinedChoice (fits : Catalogue V) {T : ℕ} (ht : 2 ≤ T) (r : LearningRecord)
    (k : ReviewerVersion) : Action ⊕ Ending :=
  compare c s (r.book k) (wholeChoose c fits s ht (learned (r.book k)))

theorem joinedAtStart (fits : Catalogue V) {T : ℕ} (ht : 2 ≤ T)
    (scheduled : Finset Key) (k : ReviewerVersion) (hand : SituatedFitRow.InHand c fits s) :
    joinedChoice c s fits ht (startLearning scheduled) k = .inl (SituatedNextMove.choose c fits s ht hand) := by
  have chosen := asToday c fits s ht hand
  unfold joinedChoice
  rw [show learned ((startLearning scheduled).book k) = 1 from LifecycleReviewerTrust.startPrecision,chosen]
  by_cases done : LifecycleClick.delivered s = true
  · simp [compare,done,SituatedNextMove.choose]
  · have openMission : LifecycleClick.delivered s = false := Bool.eq_false_iff.mpr done
    simp [compare,openMission,startLearning,emptyBook,initial]

end FaultMenu

namespace Streak

open LifecycleReviewerTrust (step precision provisional checkedAgreement)

private theorem logBounds : (2197/1000 : ℝ) ≤ Real.log 9 ∧ Real.log 9 ≤ 2198/1000 := by
  rw [show (9 : ℝ) = 3^2 by norm_num, Real.log_pow]
  norm_num
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

private def poly (u : ℝ) := ∑ m ∈ Finset.range 8, u ^ m / m.factorial
private def err (u : ℝ) := u^8 * (9/322560)

private theorem expWindow (u : ℝ) (lo : 0 ≤ u) (hi : u ≤ 1) :
    poly u - err u ≤ Real.exp u ∧ Real.exp u ≤ poly u + err u := by
  have bound := Real.exp_bound (x := u) (n := 8) (by rwa [abs_of_nonneg lo]) (by decide)
  rw [abs_of_nonneg lo] at bound
  have cert : |Real.exp u - poly u| ≤ err u := by
    norm_num [poly, err, Nat.factorial] at bound ⊢
    exact bound
  constructor <;> linarith [(abs_le.mp cert).1, (abs_le.mp cert).2]

private theorem agreementLower (r p : ℝ) (pos : 0 < r)
    (box : 2197/1000/r ≤ 1) (hi : p ≤ 1)
    (bound : p ≤ (1-p) * (poly (2197/1000/r) - err (2197/1000/r))) :
    p ≤ agreement (1/r) := by
  let u := (2197/1000 : ℝ) / r
  let v := Real.log 9 / r
  have e : poly u - err u ≤ Real.exp v :=
    (expWindow u (by dsimp [u]; positivity) box).1.trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right logBounds.1 pos.le))
  rw [agreement, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9),
    show Real.log 9 * (1/r) = v by simp [v, div_eq_mul_inv]]
  apply (le_div_iff₀ (by positivity)).2
  change p ≤ (1-p) * (poly u - err u) at bound
  nlinarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hi)]

private theorem agreementUpper (r p : ℝ) (pos : 0 < r)
    (box : 2198/1000/r ≤ 1) (hi : p ≤ 1)
    (bound : (1-p) * (poly (2198/1000/r) + err (2198/1000/r)) ≤ p) :
    agreement (1/r) ≤ p := by
  let u := (2198/1000 : ℝ) / r
  let v := Real.log 9 / r
  have e : Real.exp v ≤ poly u + err u :=
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right logBounds.2 pos.le)).trans
      (expWindow u (by dsimp [u]; positivity) box).2
  rw [agreement, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9),
    show Real.log 9 * (1/r) = v by simp [v, div_eq_mul_inv]]
  apply (div_le_iff₀ (by positivity)).2
  change (1-p) * (poly u + err u) ≤ p at bound
  nlinarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hi)]

/-- Constructed independent refutations on distinct judgment keys. -/
def refuted (n : ℕ) : Receipt :=
  ⟨⟨⟨"constructed", "row", "text", "statement", n⟩, "reviewer", "word", .adequate⟩,
    .reviewed, n+1, "other reviewer", "check", .recordedMismatch⟩

theorem independent (n : ℕ) :
    LifecycleReviewerTable.independent (refuted n).judgment (refuted n).later
      (refuted n).reader (refuted n).ticket = true := by
  simp [LifecycleReviewerTable.independent, refuted]

def history : ℕ → TrustRecord
  | 0 => initial
  | n+1 => observe (history n) (refuted n)

private theorem keyOrder (n : ℕ) :
    ∀ k ∈ (history n).table.seen, k.place < n := by
  induction n with
  | zero => simp [history, initial, LifecycleReviewerTrust.initial]
  | succ n ih =>
    intro k hk
    simp only [history, observe] at hk
    split at hk
    · exact (ih k hk).trans (Nat.lt_succ_self _)
    · rename_i no
      have fresh : (refuted n).id ∉ (history n).table.seen := fun h => no (.inr h)
      simp only [LifecycleReviewerTrust.update, if_neg fresh, Finset.mem_insert] at hk
      rcases hk with eq|old
      · subst k
        exact Nat.lt_succ_self _
      · exact (ih k old).trans (Nat.lt_succ_self _)

private theorem rateStepFor (r : ℝ) (a : Receipt) :
    let q := step provisional seed r a
    1 ≤ q ∧ q = max 1 (r + (agreement (1/q) - checkedAgreement a) * Real.log 9) := by
  intro q
  have eq : precision provisional q = 1/q := by
    norm_num [precision, provisional, PrecisionSettings.priorPrecision]
  have z := (LifecycleReviewerTrust.preciseAfter seed r a).symm
  change LifecycleReviewerTrust.settled provisional seed r a =
    precision provisional q at z
  rw [eq] at z
  have h : q = max 1 (r + (agreement (1/q) - checkedAgreement a) * Real.log 9) := by
    change LifecycleReviewerTrust.step provisional seed r a = _
    rw [LifecycleReviewerTrust.step]
    change max 1 (1 * LifecycleReviewerTrust.rawRate seed r a
      (LifecycleReviewerTrust.settled provisional seed r a) + (1 - 1) * 1) = _
    rw [LifecycleReviewerTrust.seedRate, z]
    simp
  exact ⟨(le_max_left _ _).trans h.ge, h⟩

private theorem rateStep (r : ℝ) (i : ℕ) :
    let q := step provisional seed r (refuted i)
    1 ≤ q ∧ q = max 1 (r + (agreement (1/q) - 1/10) * Real.log 9) := by
  have checked : checkedAgreement (refuted i) = 1/10 := by
    norm_num [checkedAgreement, LifecycleReviewerTrust.estimate, refuted,
      (LifecycleReviewerTable.estimateValues _).2]
  simpa only [checked] using rateStepFor r (refuted i)

private theorem nextBox (r a b l u pl pu : ℝ) (i : ℕ)
    (beforeLo : a ≤ r) (beforeHi : r ≤ b)
    (_lo : 1 ≤ l) (hi : 1 ≤ u) (baseLo : 1/10 ≤ pl) (baseHi : 1/10 ≤ pu)
    (agreeLo : pl ≤ agreement (1/l)) (agreeHi : agreement (1/u) ≤ pu)
    (below : l ≤ a + (pl - 1/10) * (2197/1000))
    (above : b + (pu - 1/10) * (2198/1000) ≤ u) :
    l ≤ step provisional seed r (refuted i) ∧ step provisional seed r (refuted i) ≤ u := by
  let q := step provisional seed r (refuted i)
  obtain ⟨floor, eq⟩ := rateStep r i
  have logpos : 0 ≤ Real.log 9 := by linarith [logBounds.1]
  constructor
  · by_contra! h
    have ag : pl ≤ agreement (1/q) :=
      agreeLo.trans (agreementMono.monotone
        (one_div_le_one_div_of_le (by linarith : 0 < q) h.le))
    have low := mul_le_mul (show pl - 1/10 ≤ agreement (1/q) - 1/10 by linarith)
      logBounds.1 (by norm_num : (0 : ℝ) ≤ 2197/1000) (by linarith)
    have core : r + (agreement (1/q) - 1/10) * Real.log 9 ≤ q := by
      exact (le_max_right _ _).trans eq.ge
    linarith
  · by_contra! h
    have ag : agreement (1/q) ≤ pu :=
      (agreementMono.monotone (one_div_le_one_div_of_le (by linarith : 0 < u) h.le)).trans agreeHi
    have high := mul_le_mul (show agreement (1/q) - 1/10 ≤ pu - 1/10 by linarith)
      logBounds.2 logpos (by linarith)
    have aux : r + (agreement (1/q) - 1/10) * Real.log 9 ≤ u := by linarith
    exact h.not_ge (eq.le.trans (max_le hi aux))

private theorem historyStep (n : ℕ) (h : (history n).named = false) :
    (history (n+1)).table.rate = step provisional seed (history n).table.rate (refuted n) ∧
    (history (n+1)).named = decide (agreement (learned (history (n+1))) ≤ faultMark) := by
  have fresh : (refuted n).id ∉ (history n).table.seen := by
    intro seen
    exact (Nat.lt_irrefl n) (keyOrder n _ seen)
  simp [history, observe, learned, h, LifecycleReviewerTrust.update, fresh, atMark]

private theorem belowNine (n : ℕ) (lo : 0 < (history n).table.rate)
    (hi : (history n).table.rate ≤ 9) : faultMark < agreement (learned (history n)) := by
  have bound : (5604/10000 : ℝ) ≤ agreement (1/9) := by
    apply agreementLower <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]
  have m := agreementMono.monotone (one_div_le_one_div_of_le lo hi)
  have read : learned (history n) = 1 / (history n).table.rate := by
    norm_num [learned, precision, provisional, PrecisionSettings.priorPrecision]
  rw [read]
  exact (by norm_num [faultMark] : faultMark < (5604/10000 : ℝ)).trans_le (bound.trans m)

private def Box (n : ℕ) (l u : ℝ) : Prop :=
  (history n).named = false ∧ l ≤ (history n).table.rate ∧ (history n).table.rate ≤ u

private theorem next (n : ℕ) (a b l u pl pu : ℝ) (old : Box n a b)
    (lo : 1 ≤ l) (hi : 1 ≤ u) (beforeMark : u ≤ 9)
    (baseLo : 1/10 ≤ pl) (baseHi : 1/10 ≤ pu)
    (agreeLo : pl ≤ agreement (1/l)) (agreeHi : agreement (1/u) ≤ pu)
    (below : l ≤ a + (pl - 1/10) * (2197/1000))
    (above : b + (pu - 1/10) * (2198/1000) ≤ u) :
    Box (n+1) l u := by
  obtain ⟨openNow, a', b'⟩ := old
  obtain ⟨rate, mark⟩ := historyStep n openNow
  obtain ⟨low, high⟩ := nextBox (history n).table.rate a b l u pl pu n
    a' b' lo hi baseLo baseHi agreeLo agreeHi below above
  rw [← rate] at low high
  refine ⟨?_,low,high⟩
  rw [mark, decide_eq_false_iff_not]
  exact (belowNine _ (by linarith) (high.trans beforeMark)).not_ge

private theorem zero : Box 0 1 1 := by
  simp [Box, history, initial, LifecycleReviewerTrust.initial, provisional]

private theorem one : Box 1 (235/100) (237/100) := by
  refine next _ _ _ _ _ (71806/100000) (71656/100000) zero
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · apply agreementLower <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]
  · apply agreementUpper <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]

private theorem two : Box 2 (355/100) (358/100) := by
  refine next _ _ _ _ _ (64996/100000) (64885/100000) one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · apply agreementLower <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]
  · apply agreementUpper <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]

private theorem three : Box 3 (468/100) (472/100) := by
  refine next _ _ _ _ _ (61525/100000) (61437/100000) two
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · apply agreementLower <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]
  · apply agreementUpper <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]

private theorem four : Box 4 (576/100) (581/100) := by
  refine next _ _ _ _ _ (59421/100000) (59347/100000) three
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · apply agreementLower <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]
  · apply agreementUpper <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]

private theorem five : Box 5 (681/100) (687/100) := by
  refine next _ _ _ _ _ (57996/100000) (57932/100000) four
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · apply agreementLower <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]
  · apply agreementUpper <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]

private theorem six : Box 6 (784/100) (791/100) := by
  refine next _ _ _ _ _ (56960/100000) (56903/100000) five
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · apply agreementLower <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]
  · apply agreementUpper <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]

private theorem seven : Box 7 (885/100) (893/100) := by
  refine next _ _ _ _ _ (56174/100000) (56123/100000) six
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
  · apply agreementLower <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]
  · apply agreementUpper <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]

private theorem eightRate : (984/100 : ℝ) ≤ (history 8).table.rate := by
  have eq := (historyStep 7 seven.1).1
  rw [eq]
  have h : (984/100 : ℝ) ≤ step provisional seed (history 7).table.rate (refuted 7) ∧
      step provisional seed (history 7).table.rate (refuted 7) ≤ 994/100 := by
    refine nextBox _ (885/100) (893/100) _ _ (55558/100000) (55506/100000) _
      seven.2.1 seven.2.2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (by norm_num)
    · apply agreementLower <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]
    · apply agreementUpper <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]
  exact h.1

theorem sevenOpen : (history 7).named = false := seven.1

theorem eightNamed : (history 8).named = true := by
  rw [(historyStep 7 sevenOpen).2, decide_eq_true_iff]
  have bound : agreement (1/(984/100)) ≤ (5559/10000 : ℝ) := by
    apply agreementUpper <;> norm_num [poly, err, Finset.sum_range_succ, Nat.factorial]
  have m := agreementMono.monotone (one_div_le_one_div_of_le (by norm_num) eightRate)
  have read : learned (history 8) = 1 / (history 8).table.rate := by
    norm_num [learned, precision, provisional, PrecisionSettings.priorPrecision]
  rw [read]
  exact (m.trans bound).trans (by norm_num [faultMark])

theorem markEnds {V : Type} [Fintype V] [DecidableEq V] (c : ViewOn V) (s : SavedOn V)
    (openMission : LifecycleClick.delivered s = false)
    (none : ∀ i, .attemptFill i ∉ LifecycleClick.actions c s)
    (noWrite : ∀ i, .writePattern i ∉ LifecycleClick.actions c s) :
    (history 7).named = false ∧ (history 8).named = true ∧
      afterMark c s = .fault instructionsFault :=
  ⟨sevenOpen, eightNamed, noAttemptFault c s openMission none noWrite⟩

theorem markChoice {V : Type} [Fintype V] [DecidableEq V] (c : ViewOn V) (s : SavedOn V)
    (planChoice : Action) (openMission : LifecycleClick.delivered s = false)
    (untyped : ∀ r ∈ s.mission.rows, r.hole.typing = .untyped)
    (noWrite : ∀ i, .writePattern i ∉ LifecycleClick.actions c s) :
    compare c s (history 7) planChoice = .inl planChoice ∧
      compare c s (history 8) planChoice = .inr (.fault instructionsFault) := by
  refine ⟨by simp [compare,sevenOpen,openMission], ?_⟩
  rw [markedChoice c s _ _ eightNamed openMission, noTypedFault c s openMission untyped noWrite]

private theorem tightLog : (2197224577 / 1000000000 : ℝ) ≤ Real.log 9 ∧
    Real.log 9 ≤ 2197224578 / 1000000000 := by
  rw [show (9 : ℝ) = 3^2 by norm_num,Real.log_pow]
  norm_num
  constructor <;> linarith [Real.log_three_gt_d9,Real.log_three_lt_d9]

private abbrev lowLog : ℝ := 2197224577 / 1000000000
private abbrev highLog : ℝ := 2197224578 / 1000000000
private abbrev pLow (r : ℝ) := poly (lowLog/(2*r)) - err (lowLog/(2*r))
private abbrev pHigh (r : ℝ) := poly (highLog/(2*r)) + err (highLog/(2*r))

private theorem halfExp (r : ℝ) (pos : 0 < r) (cap : highLog/(2*r) ≤ 1) :
    pLow r ≤ Real.exp (Real.log 9/(2*r)) ∧ Real.exp (Real.log 9/(2*r)) ≤ pHigh r := by
  have twoPos : 0 < 2*r := by positivity
  have lower := div_le_div_of_nonneg_right tightLog.1 twoPos.le
  have upper := div_le_div_of_nonneg_right tightLog.2 twoPos.le
  exact ⟨(expWindow _ (by positivity) (lower.trans (upper.trans cap))).1.trans (Real.exp_le_exp.mpr lower),
    (Real.exp_le_exp.mpr upper).trans (expWindow _ (by positivity) cap).2⟩

private theorem asSquare (r : ℝ) :
    agreement (1/r) = (Real.exp (Real.log 9/(2*r)))^2 / ((Real.exp (Real.log 9/(2*r)))^2 + 1) := by
  rw [agreement,Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9),
    show Real.log 9 * (1/r) = Real.log 9/(2*r) + Real.log 9/(2*r) by
      by_cases h : r = 0
      · simp [h]
      · field_simp; ring,
    Real.exp_add,pow_two]

private theorem recoverLower (r p : ℝ) (pos : 0 < r) (cap : highLog/(2*r) ≤ 1)
    (lo : 0 ≤ pLow r) (hi : p ≤ 1) (bound : p ≤ (1-p) * (pLow r)^2) :
    p ≤ agreement (1/r) := by
  rw [asSquare]
  apply (le_div_iff₀ (by positivity)).2
  have square := pow_le_pow_left₀ lo (halfExp r pos cap).1 2
  nlinarith [mul_le_mul_of_nonneg_left square (sub_nonneg.mpr hi)]

private theorem recoverUpper (r p : ℝ) (pos : 0 < r) (cap : highLog/(2*r) ≤ 1)
    (hi : p ≤ 1) (bound : (1-p) * (pHigh r)^2 ≤ p) : agreement (1/r) ≤ p := by
  rw [asSquare]
  apply (div_le_iff₀ (by positivity)).2
  have square := pow_le_pow_left₀ (Real.exp_pos _).le (halfExp r pos cap).2 2
  nlinarith [mul_le_mul_of_nonneg_left square (sub_nonneg.mpr hi)]

private theorem betweenRates (r a b l u pl pu d : ℝ) (receipt : Receipt)
    (checked : checkedAgreement receipt = d) (beforeLo : a ≤ r) (beforeHi : r ≤ b)
    (hi : 1 ≤ u) (agreeLo : pl ≤ agreement (1/l)) (agreeHi : agreement (1/u) ≤ pu)
    (below : l ≤ a + min ((pl-d)*lowLog) ((pl-d)*highLog))
    (above : b + max ((pu-d)*lowLog) ((pu-d)*highLog) ≤ u) :
    l ≤ step provisional seed r receipt ∧ step provisional seed r receipt ≤ u := by
  let q := step provisional seed r receipt
  obtain ⟨floor,eq⟩ := rateStepFor r receipt
  rw [checked] at eq
  have logpos : 0 ≤ Real.log 9 := by linarith [tightLog.1]
  constructor
  · by_contra! h
    have ag : pl ≤ agreement (1/q) := agreeLo.trans (agreementMono.monotone
      (one_div_le_one_div_of_le (by linarith : 0 < q) h.le))
    have low : min ((pl-d)*lowLog) ((pl-d)*highLog) ≤ (pl-d)*Real.log 9 := by
      by_cases sign : 0 ≤ pl-d
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left tightLog.1 sign)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left tightLog.2 (le_of_not_ge sign))
    have prod := mul_le_mul_of_nonneg_right (sub_le_sub_right ag d) logpos
    have core : r + (agreement (1/q)-d)*Real.log 9 ≤ q := (le_max_right _ _).trans eq.ge
    linarith
  · by_contra! h
    have ag : agreement (1/q) ≤ pu :=
      (agreementMono.monotone (one_div_le_one_div_of_le (by linarith : 0 < u) h.le)).trans agreeHi
    have high : (pu-d)*Real.log 9 ≤ max ((pu-d)*lowLog) ((pu-d)*highLog) := by
      by_cases sign : 0 ≤ pu-d
      · exact (mul_le_mul_of_nonneg_left tightLog.2 sign).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left tightLog.1 (le_of_not_ge sign)).trans (le_max_left _ _)
    have prod := mul_le_mul_of_nonneg_right (sub_le_sub_right ag d) logpos
    exact h.not_ge (eq.le.trans (max_le hi (by linarith)))

private def confirmed (i : ℕ) : Receipt := { refuted (i+1) with result := .passingWitness }

/-- One refutation followed by the stated number of independent confirmations. -/
def recovery : ℕ → TrustRecord
  | 0 => history 1
  | n+1 => observe (recovery n) (confirmed n)

private theorem recoveryStep (n : ℕ) (h : (recovery n).named = false)
    (fresh : (confirmed n).id ∉ (recovery n).table.seen) :
    (recovery (n+1)).table.rate = step provisional seed (recovery n).table.rate (confirmed n) ∧
    (recovery (n+1)).table.seen = insert (confirmed n).id (recovery n).table.seen ∧
    (recovery (n+1)).named = atMark (learned (recovery (n+1))) := by
  simp [recovery,observe,learned,h,LifecycleReviewerTrust.update,fresh]

private theorem recoveryRead (n : ℕ) : learned (recovery n) = 1 / (recovery n).table.rate := by
  norm_num [learned,precision,provisional,PrecisionSettings.priorPrecision]

private def RecoveryBox (n : ℕ) (l u : ℝ) : Prop :=
  (recovery n).named = false ∧
    (∀ k ∈ (recovery n).table.seen, k.place ≤ n) ∧
    l ≤ (recovery n).table.rate ∧ (recovery n).table.rate ≤ u

private theorem recoverNext (n : ℕ) (a b l u pl pu : ℝ) (old : RecoveryBox n a b)
    (lo : 0 < l) (hi : 1 ≤ u) (guard : u ≤ 9)
    (agreeLo : pl ≤ agreement (1/l)) (agreeHi : agreement (1/u) ≤ pu)
    (below : l ≤ a + min ((pl-9/10)*lowLog) ((pl-9/10)*highLog))
    (above : b + max ((pu-9/10)*lowLog) ((pu-9/10)*highLog) ≤ u) : RecoveryBox (n+1) l u := by
  obtain ⟨opened,older,a',b'⟩ := old
  have fresh : (confirmed n).id ∉ (recovery n).table.seen := by
    intro mem
    have lt := older _ mem
    change n+1 ≤ n at lt
    omega
  obtain ⟨rate,seen,mark⟩ := recoveryStep n opened fresh
  have checked : checkedAgreement (confirmed n) = 9/10 := by
    norm_num [checkedAgreement,LifecycleReviewerTrust.estimate,confirmed,refuted,
      (LifecycleReviewerTable.estimateValues _).1]
  obtain ⟨lower,upper⟩ := betweenRates _ a b l u pl pu _ _ checked a' b' hi agreeLo agreeHi below above
  rw [← rate] at lower upper
  refine ⟨?_,?_,lower,upper⟩
  · rw [mark,atMark,decide_eq_false_iff_not,recoveryRead]
    have p : (5604/10000 : ℝ) ≤ agreement (1/9) := by
      apply agreementLower <;> norm_num [poly,err,Finset.sum_range_succ,Nat.factorial]
    have m := agreementMono.monotone (one_div_le_one_div_of_le (lo.trans_le lower) (upper.trans guard))
    exact ((by norm_num [faultMark] : faultMark < (5604/10000 : ℝ)).trans_le (p.trans m)).not_ge
  · intro k mem
    rw [seen,Finset.mem_insert] at mem
    rcases mem with rfl|prior
    · exact le_rfl
    · exact (older k prior).trans (Nat.le_succ n)

private theorem recoveryZero : RecoveryBox 0 (23567/10000) (23571/10000) := by
  have rate : (recovery 0).table.rate = step provisional seed 1 (refuted 0) := (historyStep 0 zero.1).1
  have checked : checkedAgreement (refuted 0) = 1/10 := by
    norm_num [checkedAgreement,LifecycleReviewerTrust.estimate,refuted,
      (LifecycleReviewerTable.estimateValues _).2]
  obtain ⟨low,high⟩ := betweenRates 1 1 1 (23567/10000) (23571/10000) (7175479/10000000)
    (7175159/10000000) _ _ checked le_rfl le_rfl (by norm_num) (by
      apply recoverLower <;> norm_num [pLow,highLog,lowLog,poly,err,Finset.sum_range_succ,Nat.factorial])
    (by apply recoverUpper <;> norm_num [pHigh,highLog,lowLog,poly,err,Finset.sum_range_succ,Nat.factorial])
    (by norm_num [lowLog,highLog,min_def]) (by norm_num [lowLog,highLog,max_def])
  refine ⟨one.1,fun k h => Nat.lt_succ_iff.mp (keyOrder 1 k h),?_,?_⟩
  · rw [rate]; exact low
  · rw [rate]; exact high

private theorem recoveryOne : RecoveryBox 1 (20220/10000) (20227/10000) := by
  refine recoverNext _ _ _ _ _ (7477519/10000000) (7476812/10000000) recoveryZero
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num [lowLog,highLog,min_def])
    (by norm_num [lowLog,highLog,max_def])
  · apply recoverLower <;> norm_num [pLow,highLog,lowLog,poly,err,Finset.sum_range_succ,Nat.factorial]
  · apply recoverUpper <;> norm_num [pHigh,highLog,lowLog,poly,err,Finset.sum_range_succ,Nat.factorial]

private theorem recoveryTwo : RecoveryBox 2 (17534/10000) (17543/10000) := by
  refine recoverNext _ _ _ _ _ (7778396/10000000) (7777288/10000000) recoveryOne
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num [lowLog,highLog,min_def])
    (by norm_num [lowLog,highLog,max_def])
  · apply recoverLower <;> norm_num [pLow,highLog,lowLog,poly,err,Finset.sum_range_succ,Nat.factorial]
  · apply recoverUpper <;> norm_num [pHigh,highLog,lowLog,poly,err,Finset.sum_range_succ,Nat.factorial]

private theorem recoveryThree : RecoveryBox 3 (15456/10000) (15468/10000) := by
  refine recoverNext _ _ _ _ _ (8055885/10000000) (8054164/10000000) recoveryTwo
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num [lowLog,highLog,min_def])
    (by norm_num [lowLog,highLog,max_def])
  · apply recoverLower <;> norm_num [pLow,highLog,lowLog,poly,err,Finset.sum_range_succ,Nat.factorial]
  · apply recoverUpper <;> norm_num [pHigh,highLog,lowLog,poly,err,Finset.sum_range_succ,Nat.factorial]

theorem thirdConfirmation :
    (8054/10000 : ℝ) ≤ agreement (learned (recovery 3)) ∧
    agreement (learned (recovery 3)) ≤ 8056/10000 ∧
    readAgreement (learned (recovery 3)) = 805/1000 := by
  have lo : (8054/10000 : ℝ) ≤ agreement (1/(15468/10000)) := by
    apply recoverLower <;> norm_num [pLow,highLog,lowLog,poly,err,Finset.sum_range_succ,Nat.factorial]
  have hi : agreement (1/(15456/10000)) ≤ (8056/10000 : ℝ) := by
    apply recoverUpper <;> norm_num [pHigh,highLog,lowLog,poly,err,Finset.sum_range_succ,Nat.factorial]
  have lower := lo.trans (agreementMono.monotone (one_div_le_one_div_of_le
    (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 15456/10000) recoveryThree.2.2.1) recoveryThree.2.2.2))
  have upper := (agreementMono.monotone (one_div_le_one_div_of_le (by norm_num) recoveryThree.2.2.1)).trans hi
  rw [← recoveryRead 3] at lower upper
  have guard : guardPrecision ≤ learned (recovery 3) := by
    apply agreementMono.le_iff_le.mp
    rw [guardAtThreshold]
    norm_num [freshApprovalFloor]
    linarith
  refine ⟨lower,upper,?_⟩
  have floored : ⌊agreement (learned (recovery 3)) * (readingDenominator : ℝ)⌋ = 805 := by
    apply Int.floor_eq_iff.mpr
    norm_num [ChanceReading.denominator,readingDenominator]
    constructor <;> linarith
  rw [readAgreement,ChanceReading.down,effective,max_eq_right guard,floored]
  norm_num [ChanceReading.denominator,readingDenominator]


end Streak

namespace Example

open LifecycleReviewerTrust (readingCost score)
open LifecycleReviewerTable (wanted)
open SituatedTypingChoice.Forecast (riskAt)

/-- An upheld first approval is the near case. This uses the same receipt
update as a refutation, on a receipt with its independent check changed. -/
def upheld : Receipt := { Streak.refuted 0 with result := .passingWitness }

theorem nearPrecision : learned (observe initial upheld) = 1 := by
  simpa [observe, initial, LifecycleReviewerTrust.initial, learned,
    LifecycleReviewerTrust.update, LifecycleReviewerTrust.provisional]
    using LifecycleReviewerTrust.firstPass upheld rfl rfl

theorem near {V : Type} [Fintype V] [DecidableEq V] {T : ℕ}
    (c : ViewOn V) (fits : Catalogue V) (s : SavedOn V) (ht : 2 ≤ T)
    (ordinary : SituatedNextMove.extra c s = []) (hand : SituatedFitRow.InHand c fits s) :
    choose c fits s ht (learned (observe initial upheld)) ordinary =
      SituatedNextMove.choose c fits s ht hand := by
  rw [nearPrecision]
  exact ordinaryAsToday c fits s ht ordinary hand

theorem atGuard : effective LifecycleReviewerTrust.Example.after = guardPrecision := by
  apply max_eq_left
  apply LifecycleReviewerTrust.Example.evidence.2.trans
  by_contra! h
  have t := agreementMono h
  rw [guardAtThreshold, LifecycleReviewerTrust.agreementHalf] at t
  norm_num [freshApprovalFloor] at t

theorem guardChances :
    chance LifecycleReviewerTrust.Example.after (9/10) = 37/100 ∧
    chance LifecycleReviewerTrust.Example.after (1/2) = 1/4 := by
  have below : LifecycleReviewerTrust.Example.after ≤ guardPrecision := by
    exact (le_max_right _ _).trans atGuard.le
  norm_num [chance,approval,readAgreementAtGuard _ below,SituatedTypingChoice.Forecast.passing]

/-- Comparison of the two single-fit plans from the supplied trust example.
The ordinary trial can also allow both additions on distinct rows. -/
theorem changesSingleFits :
    score seed (effective 1) {0} (9/10) < score seed (effective 1) wanted (1/2) ∧
    score seed (effective LifecycleReviewerTrust.Example.after) wanted (1/2) <
      score seed (effective LifecycleReviewerTrust.Example.after) {0} (9/10) := by
  refine ⟨?_, ?_⟩
  · rw [effectiveOne]
    exact LifecycleReviewerTrust.Example.firstChoice
  · have cmp := LifecycleReviewerTable.nextChoice
    unfold LifecycleReviewerTable.short LifecycleReviewerTable.whole LifecycleReviewerTable.score at cmp
    rw [LifecycleReviewerTable.chances.2.2.1, LifecycleReviewerTable.chances.2.2.2] at cmp
    change readingCost seed (effective LifecycleReviewerTrust.Example.after) + _ <
      readingCost seed (effective LifecycleReviewerTrust.Example.after) + _
    rw [(LifecycleReviewerTrust.Example.chances _).1,(LifecycleReviewerTrust.Example.chances _).2,
      atGuard,guardAtThreshold]
    norm_num [freshApprovalFloor]
    linarith

/-- The order change in the comparison with just the two single-fit plans. -/
theorem changes :
    LifecycleReviewerTrust.Example.choose (effective 1) = .short ∧
    LifecycleReviewerTrust.Example.choose (effective LifecycleReviewerTrust.Example.after) = .whole := by
  obtain ⟨short, whole⟩ := changesSingleFits
  unfold LifecycleReviewerTrust.Example.choose
  exact ⟨if_pos short, if_neg (not_lt_of_gt whole)⟩

end Example

namespace WholeMenu

open SituatedNoReturn (G weight seen law point reading price)
open SituatedPlanFuel (padded)
open SituatedTypingChoice (adequacy entropy)
open scoped ENNReal

section Reading

variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  (z : ℝ) (x : Finset V) (q : EndPrediction V A Empty) {T : ℕ}

omit [Fintype V] [Fintype A] in
private theorem emitted (p : Partial A Empty) (a b : Finset V) (h : Hidden A (Bits A))
    (o : O V A Empty) :
    likelihood z (a,b,p,h) o = if o.1 = reading p a then verdict z p h.2 o.2 else 0 := by
  rcases o with ⟨⟨d,f,g⟩,w⟩
  cases e : p.last <;> cases f <;> cases g <;>
    simp [likelihood,Readers.situatedOpenA,Readers.fitA,Readers.reviewA,
      SituatedMissionTrial.Provisional.reader,reading,SituatedBuildState.start,
      SituatedBuildState.build,e,dueMass,noneDueMass,SituatedPlanSeparation.readers] <;> split_ifs <;>
      simp_all [dueMass,noneDueMass]

private theorem averaged (p : Partial A Empty) (d : SituatedTypingChoice.D) :
    (∑ h : Hidden A (Bits A), verdict z p h.2 d * SituatedMissionTrial.Provisional.hidden h) =
      SituatedNoReturn.verdict p d := by
  let flip : Bits A ≃ Bits A := ⟨fun v j => !(v j), fun v j => !(v j),
    by intro v; funext j; simp, by intro v; funext j; simp⟩
  let f := fun h : Hidden A (Bits A) => verdict z p h.2 d * SituatedMissionTrial.Provisional.hidden h
  change ∑ h, f h = _
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [two_mul]
  conv_lhs => rhs; rw [← Equiv.sum_comp ((Equiv.refl _).prodCongr flip) f]
  rw [← Finset.sum_add_distrib]
  have eq (h : Hidden A (Bits A)) : f h + f (h.1,flip h.2) =
      (SituatedNoReturn.verdict p d + SituatedNoReturn.verdict p d) *
        SituatedMissionTrial.Provisional.hidden h := by
    change verdict z p h.2 d * _ + verdict z p (fun j => !(h.2 j)) d * _ = _
    rw [show SituatedMissionTrial.Provisional.hidden (h.1,flip h.2) =
      SituatedMissionTrial.Provisional.hidden h from rfl,← add_mul]
    cases e : p.last with
    | none => simp [verdict,e,SituatedNoReturn.verdict]
    | some i =>
      cases d <;> simp [verdict,e,SituatedNoReturn.verdict,dueMass]
      rename_i w
      cases w <;> cases h.2 i <;>
        norm_num [reviewLawReads, show TypingVerdict.inadequate ≠ .adequate by decide]
  change ∑ h, (f h + f (h.1,flip h.2)) = _
  simp_rw [eq]
  rw [← Finset.mul_sum,SituatedMissionTrial.Provisional.total,mul_one,two_mul]

private theorem rowWithTrust (t : SituatedFitRow.ModelTrial V A T) (p : Partial A Empty)
    (a b : Finset V) (h : Hidden A (Bits A)) :
    rowEntropy (readTrial z t).gen.model (a,b,p,h) =
      if p.last = none then 0 else Real.binEntropy ((readAgreement z : ℝ)) := by
  rw [rowEntropy,Fintype.sum_prod_type]
  change -(∑ o, ∑ v, likelihood z (a,b,p,h) (o,v) *
    Real.log (likelihood z (a,b,p,h) (o,v))) = _
  simp_rw [emitted]
  simp only [ite_mul,zero_mul,Finset.sum_ite_irrel]
  simp
  cases e : p.last with
  | none => simp [verdict,e,noneDueMass]
  | some i =>
    simp [verdict,e,dueMass,SituatedTypingChoice.sumVerdicts,
      reviewLawReads,show TypingVerdict.inadequate ≠ .adequate by decide,
      Real.binEntropy]
    cases h.2 i <;> simp [add_comm]

private theorem rolls (t : SituatedFitRow.ModelTrial V A T) (σ : ℕ → Move A Empty) (n : ℕ) :
    rolloutState (readTrial z t).gen.model σ n = rolloutState t.gen.model σ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext y
    rw [rolloutState_succ,rolloutState_succ,ih]
    rfl

private theorem outcomes (t : SituatedFitRow.ModelTrial V A T)
    (hm : t.gen.model = SituatedNoReturn.model x q) (σ : ℕ → Move A Empty)
    (n : ℕ) (p : Partial A Empty) (r : Finset V → ℝ)
    (roll : rolloutState (SituatedNoReturn.model x q) σ n = law q p r) (o : O V A Empty) :
    predictedOutcome (readTrial z t).gen.model σ n o =
      predictedOutcome (SituatedNoReturn.model x q) σ n o := by
  rw [SituatedNoReturn.projected x q σ n p r roll]
  unfold predictedOutcome
  rw [rolls,hm,roll,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Finset V), Fintype.sum_prod_type (α₁ := Partial A Empty)]
  change (∑ a, ∑ b, ∑ d, ∑ h, likelihood z (a,b,d,h) o * law q p r (a,b,d,h)) = _
  simp only [law,emitted,ite_mul,mul_ite,mul_zero,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  have avg (a b : Finset V) :
      ∑ h : Hidden A (Bits A), verdict z p h.2 o.2 *
        (r a * q.mass p a b * SituatedMissionTrial.Provisional.hidden h) =
        r a * q.mass p a b * SituatedNoReturn.verdict p o.2 := by
    rw [← averaged z p o.2,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [avg]
  simp only [← Finset.sum_mul,← Finset.mul_sum,q.rowsum,mul_one]
  rw [Finset.sum_eq_single o.1.1.1]
  · intro a _ ne
    rw [if_neg (fun e => ne (congrArg (·.1.1) e).symm)]
  · simp

private theorem ambiguityWithTrust (t : SituatedFitRow.ModelTrial V A T)
    (hm : t.gen.model = SituatedNoReturn.model x q) (σ : ℕ → Move A Empty)
    (n : ℕ) (p : Partial A Empty) (r : Finset V → ℝ)
    (roll : rolloutState (SituatedNoReturn.model x q) σ n = law q p r) :
    stepAmbiguity (readTrial z t).gen.model σ n =
      if p.last = none then 0 else Real.binEntropy ((readAgreement z : ℝ)) := by
  have eq (s : S V A Empty) :
      rolloutState (readTrial z t).gen.model σ n s * rowEntropy (readTrial z t).gen.model s =
        rolloutState (readTrial z t).gen.model σ n s *
          (if p.last = none then 0 else Real.binEntropy ((readAgreement z : ℝ))) := by
    rw [rolls,hm,roll]
    rcases s with ⟨a,b,c,h⟩
    simp only [law,rowWithTrust]
    split <;> simp_all
  unfold stepAmbiguity
  simp_rw [eq]
  rw [← Finset.sum_mul,rolloutState_sum,one_mul]

private theorem firstLaw (t : SituatedFitRow.ModelTrial V A T)
    (hm : t.gen.model = SituatedNoReturn.model x q) (s : S V A Empty) :
    (readTrial z t).gen.model.A s (seen x 0) * (readTrial z t).gen.model.q₀ s =
      (readTrial z t).gen.model.q₀ s := by
  have shape : (readTrial z t).gen.model.q₀ s = (if s.1 = x ∧ s.2.2.1 = start then
    (SituatedTypingChoice.stay (I := A) (J := Empty)).mass start x s.2.1 * SituatedMissionTrial.Provisional.hidden s.2.2.2 else 0) := by
    change t.gen.model.q₀ s = _
    rw [hm]
    rfl
  rw [shape]
  split_ifs with h
  · have eq : likelihood z s (seen x 0) = 1 := by
      simp [likelihood,Readers.situatedOpenA,Readers.fitA,Readers.reviewA,seen,verdict,
        start,noneDueMass,SituatedBuildState.start,SituatedBuildState.build,h.1,h.2]
    change likelihood z s (seen x 0) * _ = _
    rw [eq,one_mul]
  · exact mul_zero _

private theorem initialRead (t : SituatedFitRow.ModelTrial V A T)
    (hm : t.gen.model = SituatedNoReturn.model x q) :
    ExactBeliefTrajectory.observationProbability (readTrial z t).gen.model.A noTransition
      (seen (A := A) x 0) (readTrial z t).gen.model.q₀ = 1 := by
  rw [ExactBeliefTrajectory.observationProbability,predictedState_noTransition]
  simp_rw [firstLaw z x q t hm]
  exact (readTrial z t).gen.model.q₀_sum

private theorem initialUnder (t : SituatedFitRow.ModelTrial V A T)
    (hm : t.gen.model = SituatedNoReturn.model x q) (π : Policy (Move A Empty) T) :
    (readTrial z t).beliefUnder (seen x) π 0 =
      some (initialBeliefAsBelief (readTrial z t).gen.model) := by
  rw [Trial.beliefUnder]
  let m := (readTrial z t).gen.model
  have prob := initialRead z x q t hm
  cases e : bayesUpdate m noTransition noTransition_nonneg (seen x 0) (initialBeliefAsBelief m) with
  | none => exact (one_ne_zero (prob.symm.trans ((bayesUpdate_eq_none_iff _ _ _ _ _).mp e))).elim
  | some b =>
    apply congrArg some
    have hh := bayesUpdate_eq_some _ _ _ _ _ _ e
    change ExactBeliefTrajectory.exactUpdate _ _ _ _ = _ at hh
    unfold ExactBeliefTrajectory.exactUpdate at hh
    change ExactBeliefTrajectory.observationProbability m.A noTransition (seen x 0) m.q₀ = 1 at prob
    simp only [initialBeliefAsBelief,prob,one_ne_zero,if_false,div_one,predictedState_noTransition,
      Option.some.injEq] at hh
    have eq : b.p = m.q₀ := hh.symm.trans (funext (firstLaw z x q t hm))
    cases b
    simp only [initialBeliefAsBelief] at eq ⊢
    congr

private theorem zeroF (t : SituatedFitRow.ModelTrial V A T)
    (hm : t.gen.model = SituatedNoReturn.model x q) (π : Policy (Move A Empty) T) :
    (readTrial z t).freeEnergy (seen x) π 0 = 0 := by
  rw [Trial.freeEnergy,Trial.stepFreeEnergy_zero _ _ _ (initialUnder z x q t hm π),
    initialRead z x q t hm]
  simp

private theorem eval (t : SituatedFitRow.ModelTrial V A T)
    (hm : t.gen.model = SituatedNoReturn.model x q) (hn : (readTrial z t).novelty = fun _ _ => 0)
    (π : Policy (Move A Empty) T) :
    G (readTrial z t) x π = horizonEFE (readTrial z t).gen.model t.horizon_pos π (t.gen.C.shift 0).mass := by
  unfold G Trial.expectedFreeEnergy
  rw [initialUnder z x q t hm]
  simp only [dif_pos t.horizon_pos,planningModel_initial,Trial.noveltyFrom,Trial.noveltyStep,hn,
    mul_zero,Finset.sum_const_zero,EReal.coe_zero,sub_zero,DarkTower.AIF.expectedFreeEnergy]
  have eq : restOfPolicy π 0 = π := by
    funext j
    exact congrArg π (Fin.ext (Nat.zero_add _))
  rw [eq]
  rfl
end Reading

section Scores
variable {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
  (z : ℝ) (q : EndPrediction V A Empty) (w : Finset V)
  (t : SituatedFitRow.ModelTrial V A 3)
  (hm : t.gen.model = SituatedNoReturn.model ∅ q)
  (hc : t.gen.C = preference w)
  (hn : (readTrial z t).novelty = fun _ _ => 0)
  (idle : ∀ p y a, p.phase ≠ .justHanded → q.mass p y a = if a = y then 1 else 0)

private abbrev hCost (A : Type) [Fintype A] (w : Finset V) (n : ℕ) :=
  Real.log (1 / price (A := A) w ∅ n)

private abbrev baseCost := hCost A w 1 + hCost A w 2 + hCost A w 3
private abbrev wordCost (z : ℝ) := Real.binEntropy ((readAgreement z : ℝ)) - Real.log 2

include hm in
private theorem term (σ : ℕ → Move A Empty) (n : ℕ) (p : Partial A Empty) (r : Finset V → ℝ)
    (roll : rolloutState (SituatedNoReturn.model ∅ q) σ n = law q p r) :
    stepTerm (readTrial z t).gen.model σ n (preference w).mass =
      stepTerm (SituatedNoReturn.model ∅ q) σ n (preference w).mass +
        (↑(if p.last = none then 0 else Real.binEntropy ((readAgreement z : ℝ)) - SituatedTypingChoice.entropy) : EReal) := by
  simp only [stepTerm,ambiguityWithTrust z ∅ q t hm σ n p r roll,
    SituatedNoReturn.ambiguity ∅ q σ n p r roll]
  have risk : stepRisk (readTrial z t).gen.model σ n ((preference w).mass n) =
      stepRisk (SituatedNoReturn.model ∅ q) σ n ((preference w).mass n) := by
    unfold stepRisk
    simp_rw [outcomes z ∅ q t hm σ n p r roll]
  rw [risk,add_assoc,← EReal.coe_add]
  split <;> simp_all

omit [DecidableEq A] in
private theorem readingCost (n : ℕ) :
    Real.log (1/2 / price (A := A) w ∅ n) = hCost A w n - Real.log 2 := by
  rw [show (1:ℝ)/2 / price (A := A) w ∅ n =
    (1 / price (A := A) w ∅ n) / 2 by ring,
    Real.log_div (div_ne_zero one_ne_zero (SituatedNoReturn.pricePos w ∅ n (A := A)).ne') (by norm_num)]

include hm hc hn in
private theorem three (π : Policy (Move A Empty) 3) :
    G (readTrial z t) ∅ π =
      ∑ n : Fin 3, stepTerm (readTrial z t).gen.model (policySeq t.horizon_pos π)
        (n.val + 1) (preference w).mass := by
  rw [eval z ∅ q t hm hn,Preference.shift,hc,horizonEFE]
  simp

include hm hc hn idle in
private theorem single (i : A) :
    G (readTrial z t) ∅ (padded 3 [i]) =
      ↑(baseCost (A := A) w + wordCost z +
        SituatedNoReturn.visibleCost w (q.mass (SituatedPlanFuel.Example.goal i) ∅)) := by
  let σ := policySeq t.horizon_pos (padded 3 [i])
  have first : σ 0 = .addSquare i := rfl
  have rest : ∀ k, σ (k+1) = .handOver := by
    intro k
    simp [σ,policySeq,padded,SituatedAllowedPlans.moves]
    intro h
    have : k < 2 := by omega
    interval_cases k <;> rfl
  obtain ⟨p1,l1,_,_,_,r1⟩ := SituatedNoReturn.addRoll ∅ q idle σ i first rest 0
  obtain ⟨p2,l2,_,_,_,r2⟩ := SituatedNoReturn.addRoll ∅ q idle σ i first rest 1
  obtain ⟨p3,l3,_,_,_,r3⟩ := SituatedNoReturn.addRoll ∅ q idle σ i first rest 2
  rw [three z q w t hm hc hn,Fin.sum_univ_three]
  change stepTerm _ σ 1 _ + stepTerm _ σ 2 _ + stepTerm _ σ 3 _ = _
  rw [term z q w t hm _ _ _ _ r1, term z q w t hm _ _ _ _ r2, term z q w t hm _ _ _ _ r3]
  norm_num at l1 l2 l3
  simp only [l1,l2,l3,Option.some_ne_none,if_false,if_true,EReal.coe_zero,add_zero]
  have evalBase := SituatedNoReturn.evaluated t ∅ q hm (show t.novelty = _ from hn)
    (padded 3 [i])
  rw [Preference.shift,hc,hm,horizonEFE,Fin.sum_univ_three] at evalBase
  change G t ∅ (padded 3 [i]) = stepTerm _ σ 1 _ + stepTerm _ σ 2 _ + stepTerm _ σ 3 _ at evalBase
  have move : stepTerm (SituatedNoReturn.model ∅ q) σ 1 (preference w).mass +
        ↑(Real.binEntropy ((readAgreement z : ℝ)) - SituatedTypingChoice.entropy) +
        stepTerm (SituatedNoReturn.model ∅ q) σ 2 (preference w).mass +
        stepTerm (SituatedNoReturn.model ∅ q) σ 3 (preference w).mass =
        G t ∅ (padded 3 [i]) + ↑(Real.binEntropy ((readAgreement z : ℝ)) - SituatedTypingChoice.entropy) := by
    rw [evalBase]
    ac_rfl
  rw [move, SituatedPlanFuel.Example.singleG t ∅ q w idle hm hc hn rfl i]
  unfold SituatedPlanFuel.Example.firstCost SituatedPlanFuel.Example.endCost
  rw [readingCost (A := A) w 1]
  simp only [← EReal.coe_add, EReal.coe_eq_coe_iff]
  unfold baseCost hCost wordCost
  ring

include hm hc hn idle in
private theorem pair (i j : A) :
    G (readTrial z t) ∅ (padded 3 [i,j]) = ↑(baseCost (A := A) w + 2 * wordCost z) := by
  let σ := policySeq t.horizon_pos (padded 3 [i,j])
  let p1 := step (.addSquare i) (start (J := Empty))
  let p2 := step (.addSquare j) p1
  have r1 := SituatedNoReturn.advance _ _ _ _ _ _ (SituatedNoReturn.initialRoll ∅ q idle σ)
  rw [SituatedNoReturn.stationary _ idle _ (by simp [start]),show σ 0 = .addSquare i from rfl] at r1
  have r2 := SituatedNoReturn.advance _ _ _ _ _ _ r1
  rw [SituatedNoReturn.stationary _ idle _ (by simp [step,start]),
    show σ 1 = .addSquare j from rfl] at r2
  have r3 := SituatedNoReturn.advance _ _ _ _ _ _ r2
  rw [SituatedNoReturn.stationary _ idle _ (by simp [step,start]),
    show σ 2 = .handOver from rfl] at r3
  change rolloutState (SituatedNoReturn.model ∅ q) σ 1 = law q p1 (point ∅) at r1
  change rolloutState (SituatedNoReturn.model ∅ q) σ 2 = law q p2 (point ∅) at r2
  change rolloutState (SituatedNoReturn.model ∅ q) σ 3 = law q (step .handOver p2) (point ∅) at r3
  rw [three z q w t hm hc hn,Fin.sum_univ_three]
  change stepTerm _ σ 1 _ + stepTerm _ σ 2 _ + stepTerm _ σ 3 _ = _
  rw [term z q w t hm _ _ _ _ r1,term z q w t hm _ _ _ _ r2,term z q w t hm _ _ _ _ r3]
  simp only [show p1.last ≠ none by simp [p1,step,start],
    show p2.last ≠ none by simp [p1,p2,step,start],
    show (step .handOver p2).last = none by rfl,if_false,if_true,EReal.coe_zero,add_zero]
  have evalBase := SituatedNoReturn.evaluated t ∅ q hm (show t.novelty = _ from hn)
    (padded 3 [i,j])
  rw [Preference.shift,hc,hm,horizonEFE,Fin.sum_univ_three] at evalBase
  change G t ∅ (padded 3 [i,j]) = stepTerm _ σ 1 _ + stepTerm _ σ 2 _ + stepTerm _ σ 3 _ at evalBase
  have move : stepTerm (SituatedNoReturn.model ∅ q) σ 1 (preference w).mass +
        ↑(Real.binEntropy ((readAgreement z : ℝ)) - SituatedTypingChoice.entropy) +
        (stepTerm (SituatedNoReturn.model ∅ q) σ 2 (preference w).mass +
          ↑(Real.binEntropy ((readAgreement z : ℝ)) - SituatedTypingChoice.entropy)) +
        stepTerm (SituatedNoReturn.model ∅ q) σ 3 (preference w).mass =
        G t ∅ (padded 3 [i,j]) +
          ↑(Real.binEntropy ((readAgreement z : ℝ)) - SituatedTypingChoice.entropy) +
          ↑(Real.binEntropy ((readAgreement z : ℝ)) - SituatedTypingChoice.entropy) := by
    rw [evalBase]
    ac_rfl
  rw [move, SituatedPlanFuel.Example.pairG t ∅ q w idle hm hc hn i j]
  unfold SituatedPlanFuel.Example.firstCost
  rw [readingCost (A := A) w 1,readingCost (A := A) w 2]
  simp only [← EReal.coe_add,EReal.coe_eq_coe_iff]
  unfold baseCost hCost wordCost
  ring

include hm hc hn in
private theorem hand
    (allIdle : ∀ p y a, p.phase ≠ .justHanded ∨ p.squares = ∅ →
      q.mass p y a = if a = y then 1 else 0) :
    G (readTrial z t) ∅ (padded 3 ([] : List A)) = ↑(baseCost (A := A) w) := by
  let σ := policySeq t.horizon_pos (padded 3 ([] : List A))
  have all (k : ℕ) : σ k = .handOver := by
    simp [σ,policySeq,padded,SituatedAllowedPlans.moves]
    intro h
    interval_cases k <;> rfl
  obtain ⟨p1,l1,_,r1⟩ := SituatedNoReturn.handRoll ∅ q allIdle σ all 1
  obtain ⟨p2,l2,_,r2⟩ := SituatedNoReturn.handRoll ∅ q allIdle σ all 2
  obtain ⟨p3,l3,_,r3⟩ := SituatedNoReturn.handRoll ∅ q allIdle σ all 3
  rw [three z q w t hm hc hn,Fin.sum_univ_three]
  change stepTerm _ σ 1 _ + stepTerm _ σ 2 _ + stepTerm _ σ 3 _ = _
  rw [term z q w t hm _ _ _ _ r1,term z q w t hm _ _ _ _ r2,term z q w t hm _ _ _ _ r3]
  simp only [l1,l2,l3,if_true,EReal.coe_zero,add_zero]
  have value (n : ℕ) (p : Partial A Empty) (l : p.last = none)
      (r : rolloutState (SituatedNoReturn.model ∅ q) σ n = law q p (point ∅)) :
      stepTerm (SituatedNoReturn.model ∅ q) σ n (preference w).mass = ↑(hCost A w n) := by
    rw [SituatedNoReturn.finalValue ∅ q w σ n p _ r l
      (by intro a; unfold point; split <;> norm_num) (by simp [point])]
    simp [hCost,SituatedNoReturn.visibleCost,point,factWeight]
  rw [value 1 p1 l1 r1,value 2 p2 l2 r2,value 3 p3 l3 r3]
  simp [baseCost,← EReal.coe_add]
end Scores

section Example

open LifecycleFirstFit.Example (input text two other)
open LifecycleReviewerTable (wanted shortRisk wholeRisk)

/-- Constructed save. The initial row is open with a past adequate typing on
this text. The other row wants both facts and has no typing history. -/
def save : SavedOn (Fin 3) :=
  ⟨{two with wantOf := fun i => if i = "initial" then {0} else wanted},
    [.typing (LifecycleClick.judge input "previous statement" .adequate)], [], none⟩

def view : ViewOn (Fin 3) := ⟨text,input.text.contentHash,[]⟩
def fits : Catalogue (Fin 3) := []
def requests : Finset String := {"initial","other"}
abbrev I := SituatedFitRow.Entry fits requests
local instance : DecidableEq I := inferInstanceAs (DecidableEq (SituatedFitRow.Entry fits requests))
local instance : DecidableEq (S (Fin 3) I Empty) := Classical.decEq _
private abbrev h3 : 2 ≤ 3 := by decide
def a : I := .inr ⟨"initial",by simp [requests]⟩
def b : I := .inr ⟨"other",by simp [requests]⟩
private abbrev owner := SituatedFitRow.owner fits requests
private abbrev yields := SituatedFitRow.yields fits save requests
private abbrev good := SituatedFitRow.allowed view fits save requests
private abbrev prediction (z : ℝ) := forecast z view save owner yields
private abbrev base (z : ℝ) : SituatedFitRow.ModelTrial (Fin 3) I 3 :=
  SituatedFitRow.buildTrial save (prediction z) good h3
private abbrev built (z : ℝ) : SituatedFitRow.ModelTrial (Fin 3) I 3 := readTrial z (base z)

theorem menu : LifecycleClick.actions view save = {.fitRow "initial",.fitRow "other",.stop} := by
  ext u
  simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.canFill,
    LifecycleClick.fullInHand,LifecycleClick.fitsInHand,LifecycleClick.typingKeys,LifecycleClick.needsWrite,
    LifecycleClick.settled,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.held,LifecycleHoleContext.Filled,LifecycleHoleWork.CanWork,LifecycleHoleRows.Available,
    save,view,two,LifecycleFirstFit.Example.mission,LifecycleFirstFit.Example.ctx0,
    other,LifecycleStart.row,wanted,Finset.subset_iff]
  tauto

theorem requestsRead : SituatedFitRow.requests view save = requests := by
  rw [SituatedFitRow.requests,menu]
  decide

private theorem inHand : SituatedFitRow.InHand view fits save := by
  refine ⟨fun i => Fin.elim0 i,?_,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  simp [menu]

private theorem ordinary : SituatedNextMove.extra view save = [] := by
  apply SituatedNextMove.noTextList
  intro r hr
  change r ∈ [LifecycleStart.row input,other] at hr
  simp at hr
  rcases hr with rfl|rfl <;>
    simp [LifecycleSplit.parentStatement,LifecycleClick.preamble,LifecycleClick.workerReady,
      LifecycleClick.canFill,save,other,LifecycleStart.row]

private theorem held : LifecycleClick.finish save = ∅ := by
  simp [LifecycleClick.finish,save,LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,
    LifecycleHoleContext.contextOf,LifecycleHoleContext.Filled,two,LifecycleFirstFit.Example.mission,
    LifecycleFirstFit.Example.ctx0,other,LifecycleStart.row]

private theorem wants : SituatedMissionTrial.wanted save = wanted := by
  simp [SituatedMissionTrial.wanted,save,two,other,LifecycleStart.row,wanted]

private theorem attempts : SituatedHandOver.attempts view save = ∅ := by
  ext i
  simp [SituatedHandOver.attempts,menu]

private theorem free : SituatedHandOver.free save := by
  apply SituatedHandOver.noNeeds
  intro r hr
  change r ∈ [LifecycleStart.row input,other] at hr
  simp at hr
  rcases hr with rfl|rfl <;> rfl

private theorem idleOrEmpty (z : ℝ) (p : Partial I Empty) (y t : Finset (Fin 3))
    (h : p.phase ≠ .justHanded ∨ p.squares = ∅) :
    (prediction z).mass p y t = if t = y then 1 else 0 := by
  rcases h with e|e
  · simp [forecast,SituatedHandOver.predict,e]
  · simp [forecast,SituatedHandOver.predict,attempts,e,
      SituatedHandOver.units,SituatedHandOver.mass,SituatedHandOver.weight,SituatedHandOver.context,
      SituatedHandOver.massBy,SituatedHandOver.emptyEndpoint]
    split <;> simp

private theorem idle (z : ℝ) (p : Partial I Empty) (y t : Finset (Fin 3))
    (h : p.phase ≠ .justHanded) : (prediction z).mass p y t = if t = y then 1 else 0 :=
  idleOrEmpty z p y t (.inl h)

theorem typingBeliefs :
    LifecycleClick.typingBelief save "initial" = 9/10 ∧ LifecycleClick.typingBelief save "other" = 1/2 := by
  norm_num [LifecycleClick.typingBelief,save,two,other,LifecycleStart.row,LifecycleClick.judge,
    LifecycleFirstFit.breadcrumb,LifecycleFirstFit.entryFor,LifecycleFirstFit.proposal,
    LifecycleClick.pattern,LifecycleClick.patternOn,LifecycleFirstStep.Defaults.provisional,
    LifecycleTurn.Examples.instrument,show "initial" ≠ "other" by decide]

private theorem chances (z : ℝ) :
    chance z (SituatedHandOver.bound (LifecycleClick.typingBelief save (owner a))) = chance z (9/10) ∧
    chance z (SituatedHandOver.bound (LifecycleClick.typingBelief save (owner b))) = chance z (1/2) := by
  rw [show owner a = "initial" from rfl,show owner b = "other" from rfl,typingBeliefs.1,typingBeliefs.2]
  norm_num [SituatedHandOver.bound]

private theorem lawSingle (z : ℝ) (i : I) :
    (prediction z).mass (SituatedPlanFuel.Example.goal i) ∅ =
      SituatedTypingChoice.Forecast.mix
        (chance z (SituatedHandOver.bound (LifecycleClick.typingBelief save (owner i)))) ∅ (yields i) := by
  funext t
  simp only [forecast,SituatedHandOver.contextFree _ _ free,SituatedHandOver.predict,
    if_pos (show (SituatedPlanFuel.Example.goal i).phase = .justHanded from rfl),
    SituatedHandOver.units,attempts, show (SituatedPlanFuel.Example.goal i).squares = {i} from rfl,
    Finset.image_empty,Finset.empty_union,Finset.image_singleton,SituatedHandOver.one,Sum.elim_inr]

private theorem costOfMix (u : Finset (Fin 3)) (ne : u ≠ ∅) (r : ℝ) :
    SituatedNoReturn.visibleCost wanted (SituatedTypingChoice.Forecast.mix r ∅ u) =
      SituatedTypingChoice.Forecast.riskAt wanted ∅ u r := by
  rw [SituatedTypingChoice.Forecast.riskPair _ _ _ _ (by simpa using ne)]
  unfold SituatedNoReturn.visibleCost
  rw [← Finset.sum_sdiff (show ({∅,u} : Finset (Finset (Fin 3))) ⊆ Finset.univ by simp)]
  have zero : ∑ t ∈ Finset.univ \ {∅,u}, SituatedTypingChoice.Forecast.mix r ∅ u t *
      Real.log (SituatedTypingChoice.Forecast.mix r ∅ u t / factWeight wanted t) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    obtain ⟨aa,bb⟩ : t ≠ ∅ ∧ t ≠ u := by simpa using (Finset.mem_sdiff.mp ht).2
    simp [SituatedTypingChoice.Forecast.mix,aa,bb]
  rw [zero,zero_add,Finset.sum_pair ne.symm]
  simp [SituatedTypingChoice.Forecast.mix,ne,Ne.symm ne,factWeight]

private theorem scores (z : ℝ) :
    G (built z) ∅ (padded 3 [a]) =
      ↑(baseCost (A := I) wanted + wordCost z + SituatedTypingChoice.Forecast.riskAt wanted ∅ {0} (chance z (9/10))) ∧
    G (built z) ∅ (padded 3 [b]) =
      ↑(baseCost (A := I) wanted + wordCost z + SituatedTypingChoice.Forecast.riskAt wanted ∅ wanted (chance z (1/2))) ∧
    (∀ i j : I, G (built z) ∅ (padded 3 [i,j]) = ↑(baseCost (A := I) wanted + 2 * wordCost z)) ∧
    G (built z) ∅ (padded 3 ([] : List I)) = ↑(baseCost (A := I) wanted) := by
  have hm : (base z).gen.model = SituatedNoReturn.model ∅ (prediction z) := by
    change _ = SituatedNoReturn.model ∅ _
    rw [← held]
    rfl
  have hc : (base z).gen.C = preference wanted := by
    change preference (SituatedMissionTrial.wanted save) = preference wanted
    rw [wants]
  refine ⟨?_,?_,pair z _ wanted _ hm hc rfl (idle z),hand z _ wanted _ hm hc rfl (idleOrEmpty z)⟩
  · rw [single z (prediction z) wanted (base z) hm hc rfl (idle z),lawSingle,(chances z).1,
      show yields a = {0} from rfl,costOfMix _ (by simp)]
  · rw [single z (prediction z) wanted (base z) hm hc rfl (idle z),lawSingle,(chances z).2,
      show yields b = wanted from rfl,costOfMix _ (by simp [wanted])]

private theorem entries (i : I) : i = a ∨ i = b := by
  cases i with
  | inl i => exact Fin.elim0 i
  | inr i =>
    have e : i.val = "initial" ∨ i.val = "other" := by
      exact (Finset.mem_insert.mp i.property).imp_right Finset.mem_singleton.mp
    exact e.imp (fun h => congrArg Sum.inr (Subtype.ext h))
      (fun h => congrArg Sum.inr (Subtype.ext h))

private theorem different : a ≠ b := by decide

private theorem goodAll (sq : Finset I) (j : Finset Empty) : good sq j := by
  refine ⟨fun i => Fin.elim0 i,?_⟩
  intro i _ k _ same
  rcases entries i with rfl|rfl <;> rcases entries k with rfl|rfl
  · rfl
  · exact (show ¬(owner a = owner b ∨ yields a = yields b) by decide).elim same
  · exact (show ¬(owner b = owner a ∨ yields b = yields a) by decide).elim same
  · rfl

def policies : List (SituatedPlanFuel.Plan I 3) :=
  [padded 3 [],padded 3 [a],padded 3 [b],padded 3 [a,b],padded 3 [b,a]]

theorem allPlans : SituatedPlanFuel.plans good 3 [a,b] = policies := by
  have sub : [a,b].sublists = [[],[a],[b],[a,b]] := by
    rw [List.sublists_cons,List.sublists_singleton]
    rfl
  have raw : SituatedPlanFuel.sequences good 3 [a,b] = [[],[a],[b],[a,b],[b,a]] := by
    unfold SituatedPlanFuel.sequences
    rw [sub]
    simp only [List.filter_cons,List.filter_nil,List.length_cons,List.length_nil,
      goodAll,and_true,decide_eq_true_eq]
    norm_num
    simp [List.permutations,List.permutationsAux2]
  rw [SituatedPlanFuel.plans,raw,List.dedup_eq_self.mpr]
  · rfl
  · apply List.Nodup.map_on
    · intro l hl k hk eq
      have short : ∀ t ∈ [[],[a],[b],[a,b],[b,a]], List.length t < 3 := by
        intro t ht
        simp at ht
        rcases ht with rfl|rfl|rfl|rfl|rfl <;> decide
      exact SituatedPlanFuel.unpad l k ((SituatedPlanFuel.padding l (short l hl)).symm.trans
        ((congrArg List.ofFn eq).trans (SituatedPlanFuel.padding k (short k hk))))
    · simp [different,Ne.symm different]
private theorem inhabitedPlans (p : SituatedPlanFuel.Plan I 3) :
    p ∈ policies ↔ CascadeBuild.Allowable good p := by
  rw [← allPlans]
  exact SituatedPlanFuel.exactPlans _ _ (by simp [different])
    (fun i => by rcases entries i with rfl|rfl <;> simp) p

private theorem currentScores (z : ℝ) :
    (↑(0:ℝ) : EReal) < -↑(2 * wordCost z) := by
  have above := (Rat.cast_le (K := ℝ)).mpr (readAgreementBounds z).1
  have ne : (readAgreement z : ℝ) ≠ (2:ℝ)⁻¹ := by
    intro eq
    rw [eq] at above
    norm_num at above
  have lt := Real.binEntropy_lt_log_two.mpr ne
  rw [← EReal.coe_neg,EReal.coe_lt_coe_iff]
  unfold wordCost
  linarith

private theorem positiveWeight (z : ℝ) (p : SituatedPlanFuel.Plan I 3) :
    0 < (built z).gen.E.weight p ↔ CascadeBuild.Allowable good p := by
  change 0 < (buildHabit good (Habit.uniform _)).weight p ↔ _
  by_cases h : CascadeBuild.Allowable good p <;> simp [buildHabit,Habit.uniform,h]

private theorem beginZero (z : ℝ) (p : SituatedPlanFuel.Plan I 3) :
    (built z).freeEnergy (seen (LifecycleClick.finish save)) p 0 = 0 :=
  zeroF z _ (prediction z) (base z) rfl p

private theorem policyWeight (z : ℝ) (p : SituatedPlanFuel.Plan I 3) (mem : p ∈ policies) :
    weight (built z) (LifecycleClick.finish save) p = EReal.exp (-G (built z) ∅ p) := by
  rw [← held]
  exact SituatedNoReturn.weightValue _ _ good rfl rfl (beginZero z) p ((inhabitedPlans p).mp mem)

private theorem pairSame (z : ℝ) :
    weight (built z) (LifecycleClick.finish save) (padded 3 [a,b]) =
      weight (built z) (LifecycleClick.finish save) (padded 3 [b,a]) := by
  rw [policyWeight _ _ (by simp [policies]),policyWeight _ _ (by simp [policies]),
    (scores z).2.2.1 a b,(scores z).2.2.1 b a]

private theorem handLoses (z : ℝ) :
    weight (built z) (LifecycleClick.finish save) (padded 3 []) <
      weight (built z) (LifecycleClick.finish save) (padded 3 [a,b]) := by
  rw [policyWeight _ _ (by simp [policies]),policyWeight _ _ (by simp [policies]),
    (scores z).2.2.2,(scores z).2.2.1 a b]
  apply EReal.exp_strictMono
  rw [← EReal.coe_neg,← EReal.coe_neg,EReal.coe_lt_coe_iff]
  have lt := currentScores z
  rw [← EReal.coe_neg,EReal.coe_lt_coe_iff] at lt
  linarith

private theorem total (z : ℝ) :
    (∑ p, weight (built z) (LifecycleClick.finish save) p) ≠ 0 ∧
      (∑ p, weight (built z) (LifecycleClick.finish save) p) ≠ ⊤ := by
  constructor
  · have handPositive : 0 < weight (built z) (LifecycleClick.finish save) (padded 3 []) := by
      rw [policyWeight _ _ (by simp [policies]),(scores z).2.2.2,← EReal.coe_neg,EReal.exp_coe]
      positivity
    exact (handPositive.trans_le (Finset.single_le_sum (f := weight (built z) (LifecycleClick.finish save))
      (fun _ _ => zero_le) (Finset.mem_univ _))).ne'
  · apply ENNReal.sum_ne_top.mpr
    intro p _
    by_cases h : CascadeBuild.Allowable good p
    · have hp := (inhabitedPlans p).mpr h
      rw [policyWeight z p hp]
      simp only [policies,List.mem_cons,List.mem_nil_iff,or_false] at hp
      obtain ⟨ga,gb,gpair,gh⟩ := scores z
      have expFinite (r : ℝ) : EReal.exp (-↑r) ≠ ⊤ := by
        rw [← EReal.coe_neg,EReal.exp_coe]
        exact ENNReal.ofReal_ne_top
      rcases hp with rfl|rfl|rfl|rfl|rfl
      · rw [gh]; exact expFinite _
      · rw [ga]; exact expFinite _
      · rw [gb]; exact expFinite _
      · rw [gpair]; exact expFinite _
      · rw [gpair]; exact expFinite _
    · unfold weight
      rw [show (built z).gen.E = buildHabit good (Habit.uniform _) from rfl,
        extendedPolicyWeight_of_not_allowable _ _ _ _ _ _ h]
      simp

private def action : I → Action := Sum.elim (SituatedNextMove.typing fits) (fun i => .fitRow i.val)

private theorem overWholeMenu (z : ℝ)
    (lt : G (built z) ∅ (padded 3 [a]) < G (built z) ∅ (padded 3 [b]) ∨
      G (built z) ∅ (padded 3 [b]) < G (built z) ∅ (padded 3 [a])) :
    winners view fits save h3 z =
      if G (built z) ∅ (padded 3 [a]) < G (built z) ∅ (padded 3 [b])
      then {some (.fitRow "initial")} else {some (.fitRow "other")} := by
  let t := built z
  let w := weight t (LifecycleClick.finish save)
  have scan := SituatedPlanFuel.full h3 save t action [a,b] good (by simp [different])
    (fun i => by rcases entries i with rfl|rfl <;> simp) (positiveWeight z) (total z) 5 (by
      rw [(SituatedPlanFuel.compared h3 save t action [a,b] good 5).2.1,allPlans]
      rfl)
  have eq : w (padded 3 [a,b]) = w (padded 3 [b,a]) := pairSame z
  have hp : w (padded 3 []) < w (padded 3 [a,b]) := handLoses z
  have finite : w (padded 3 [a,b]) ≠ ⊤ := by
    intro e
    exact (total z).2 (top_unique (e ▸ Finset.single_le_sum (f := w)
      (fun _ _ => zero_le) (Finset.mem_univ _)))
  have ha : w (padded 3 []) < w (padded 3 [a]) + w (padded 3 [a,b]) := hp.trans_le (by rw [add_comm]; exact le_self_add)
  have hb : w (padded 3 []) < w (padded 3 [b]) + w (padded 3 [a,b]) := hp.trans_le (by rw [add_comm]; exact le_self_add)
  have order (i j : I) (hi : padded 3 [i] ∈ policies) (hj : padded 3 [j] ∈ policies)
      (h : G t ∅ (padded 3 [i]) < G t ∅ (padded 3 [j])) :
      w (padded 3 [j]) + w (padded 3 [a,b]) < w (padded 3 [i]) + w (padded 3 [a,b]) := by
    apply (ENNReal.add_lt_add_iff_right finite).mpr
    change weight t _ _ < weight t _ _
    rw [policyWeight z _ hj,policyWeight z _ hi]
    exact EReal.exp_strictMono (EReal.neg_lt_neg_iff.mpr h)
  rw [winners,requestsRead]
  unfold trial
  rw [if_neg (show requests ≠ ∅ by simp [requests]),SituatedNextMove.winnersFor]
  change (SituatedNextMove.tied save h3 t).image (SituatedNextMove.translate action) = _
  rw [← scan]
  unfold SituatedPlanFuel.Record.winners SituatedPlanFuel.Record.leaders SituatedPlanFuel.compare
  dsimp only
  rw [allPlans]
  have aa : (padded 3 [a]) (0 : Fin 3) = .addSquare a := rfl
  have ab : (padded 3 [a,b]) (0 : Fin 3) = .addSquare a := rfl
  have bb : (padded 3 [b]) (0 : Fin 3) = .addSquare b := rfl
  have ba : (padded 3 [b,a]) (0 : Fin 3) = .addSquare b := rfl
  have hh : (padded 3 ([] : List I)) (0 : Fin 3) = .handOver := rfl
  have casesMove (m : Move I Empty) : m = .handOver ∨ m = .addSquare a ∨ m = .addSquare b := by
    cases m with
    | handOver => exact .inl rfl
    | addJoining j => exact j.elim
    | addSquare i =>
      rcases entries i with rfl|rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
  have maxima (m : Move I Empty) (u : Move I Empty → ENNReal) :
      (∀ j, u j ≤ u m) ↔ u .handOver ≤ u m ∧ u (.addSquare a) ≤ u m ∧ u (.addSquare b) ≤ u m := by
    refine ⟨fun h => ⟨h _,h _,h _⟩,?_⟩
    rintro ⟨h,j,k⟩ l
    rcases casesMove l with rfl|rfl|rfl
    · exact h
    · exact j
    · exact k
  change (((PlanSearch.leaders (fun p : SituatedPlanFuel.Plan I 3 => p 0)
    (PlanSearch.run (fun p => p 0) w 5 policies)).map (SituatedNextMove.translate action)).reverse.dedup.reverse).toFinset = _
  simp only [PlanSearch.leaders,PlanSearch.run,policies,List.map_cons,List.map_nil,hh,aa,ab,bb,ba,← eq]
  have actA : SituatedNextMove.translate action (.addSquare a) = some (.fitRow "initial") := rfl
  have actB : SituatedNextMove.translate action (.addSquare b) = some (.fitRow "other") := rfl
  rcases lt with left|right
  · have h := order a b (by simp [policies]) (by simp [policies]) left
    simp [if_pos left,different,Ne.symm different,maxima,ha.not_ge,ha.le,h.not_ge,h.le,actA]
  · have h := order b a (by simp [policies]) (by simp [policies]) right
    simp [if_neg right.not_gt,different,Ne.symm different,maxima,hb.not_ge,hb.le,h.not_ge,h.le,actB]

private theorem trainingGuard :
    effective (learned (Streak.history 1)) = effective LifecycleReviewerTrust.Example.after := by
  rw [LifecycleTrustChoice.Example.atGuard]
  apply max_eq_left
  have r := Streak.one.2.1
  have read : learned (Streak.history 1) = 1 / (Streak.history 1).table.rate := by
    norm_num [learned,LifecycleReviewerTrust.precision,LifecycleReviewerTrust.provisional,
      PrecisionSettings.priorPrecision]
  rw [read]
  have le : 1 / (Streak.history 1).table.rate ≤ (1/2 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) r)
  apply le.trans
  by_contra! h
  have contra := agreementMono h
  rw [guardAtThreshold,LifecycleReviewerTrust.agreementHalf] at contra
  norm_num [freshApprovalFloor] at contra

private theorem singletonOrder :
    G (built 1) ∅ (padded 3 [a]) < G (built 1) ∅ (padded 3 [b]) ∧
    G (built (learned (Streak.history 1))) ∅ (padded 3 [b]) <
      G (built (learned (Streak.history 1))) ∅ (padded 3 [a]) := by
  have first := LifecycleReviewerTable.firstChoice
  have later := LifecycleReviewerTable.nextChoice
  unfold LifecycleReviewerTable.short LifecycleReviewerTable.whole LifecycleReviewerTable.score at first later
  rw [LifecycleReviewerTable.chances.1,LifecycleReviewerTable.chances.2.1] at first
  rw [LifecycleReviewerTable.chances.2.2.1,LifecycleReviewerTable.chances.2.2.2] at later
  have startA : chance 1 (9/10) = 41/100 := by
    norm_num [chance,approval,readAgreementAtStart,SituatedTypingChoice.Forecast.passing]
  have startB : chance 1 (1/2) = 1/4 := by
    norm_num [chance,approval,readAgreementAtStart,SituatedTypingChoice.Forecast.passing]
  have same (b : ℚ) : chance (learned (Streak.history 1)) b =
      chance LifecycleReviewerTrust.Example.after b := by
    simp only [chance,approval,readAgreement,trainingGuard]
  constructor
  · rw [(scores 1).1,(scores 1).2.1,EReal.coe_lt_coe_iff,startA,startB]
    linarith
  · rw [(scores _).2.1,(scores _).1,EReal.coe_lt_coe_iff,same,same,
      LifecycleTrustChoice.Example.guardChances.1,LifecycleTrustChoice.Example.guardChances.2]
    linarith

/-- Both orders of the pair and hand-over contribute to this three-move
comparison. There is a unique winning first move on either side. -/
theorem changes :
    winners view fits save h3 1 = {some (.fitRow "initial")} ∧
      winners view fits save h3 (learned (Streak.history 1)) = {some (.fitRow "other")} := by
  refine ⟨?_,?_⟩
  · rw [overWholeMenu 1 (.inl singletonOrder.1),if_pos singletonOrder.1]
  · rw [overWholeMenu _ (.inr singletonOrder.2),if_neg singletonOrder.2.not_gt]

theorem sameAtStart : SituatedNextMove.winners view fits save h3 inHand =
    {some (.fitRow "initial")} := by
  rw [← changes.1,SituatedNextMove.ordinaryTrial _ _ _ _ inHand ordinary,winners]
  unfold SituatedFitRow.trial
  suffices same : trial view fits save h3 1 (SituatedFitRow.requests view save) =
      SituatedFitRow.trialFor view fits save (SituatedFitRow.requests view save) h3 by
    rw [same]
  rw [requestsRead]
  unfold trial SituatedFitRow.trialFor
  rw [if_neg (show requests ≠ ∅ by simp [requests]),forecastToday,readAtOne]
  have chanceEq : (fun i => SituatedHandOver.requestChance save (owner i)) =
      SituatedFitRow.chanceOf fits save requests := by
    funext i
    rcases entries i with rfl|rfl <;> rfl
  have forecastEq : SituatedHandOver.predict (SituatedHandOver.attempts view save)
      save.mission.wantOf (SituatedHandOver.rate save) yields
      (fun i => SituatedHandOver.requestChance save (owner i)) (SituatedHandOver.rateBounds save)
        (fun _ => SituatedHandOver.requestBounds save _) (SituatedHandOver.context save owner) =
      SituatedFitRow.prediction view fits save requests := by
    let predict (f : I → ℝ) (ok : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :=
      SituatedHandOver.predict (SituatedHandOver.attempts view save) save.mission.wantOf
        (SituatedHandOver.rate save) yields f (SituatedHandOver.rateBounds save) ok
        (SituatedHandOver.context save owner)
    have congrChance (f g : I → ℝ) (eq : f = g)
        (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
        predict f hf = predict g hg := by
      subst g
      rfl
    exact congrChance _ _ chanceEq _ _
  rw [forecastEq]
  rfl

theorem chosen :
    choose view fits save h3 1 ordinary = .fitRow "initial" ∧
      choose view fits save h3 (learned (Streak.history 1)) ordinary = .fitRow "other" := by
  have openMission : LifecycleClick.delivered save = false := by
    simp [LifecycleClick.delivered,LifecycleClick.settled,LifecycleFirstFit.facts,
      LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.Filled,
      LifecycleHoleContext.contextOf,save,two,LifecycleFirstFit.Example.mission,
      LifecycleFirstFit.Example.ctx0,other,LifecycleStart.row,wanted,Finset.subset_iff]
  have firstOf (i : String) (mem : Action.fitRow i ∈ LifecycleClick.actions view save) :
      SituatedNextMove.first (SituatedNextMove.ordered view save) {.fitRow i} = some (.fitRow i) := by
    have order := SituatedNextMove.covers view save mem (by simp)
    cases e : SituatedNextMove.first (SituatedNextMove.ordered view save) {.fitRow i} with
    | none => exact (SituatedNextMove.firstMiss e order (by simp)).elim
    | some a =>
      have h := Finset.mem_singleton.mp (SituatedNextMove.member e)
      subst a
      rfl
  constructor
  · have e := firstOf "initial" (by simp [menu])
    simp [choose,openMission,changes.1,e]
  · have e := firstOf "other" (by simp [menu])
    simp [choose,openMission,changes.2,e]

end Example

end WholeMenu

namespace ReadingExamples

private def trustAt (q : ℝ) : ℝ := Real.log (q / (1 - q)) / Real.log 9

private theorem agreementAt (q : ℝ) (positive : 0 < q) (below : q < 1) :
    agreement (trustAt q) = q := by
  have lg : Real.log 9 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have nz : 1 - q ≠ 0 := (sub_pos.mpr below).ne'
  unfold agreement trustAt
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9),
    mul_div_cancel₀ _ lg,Real.exp_log (div_pos positive (sub_pos.mpr below))]
  have den : q / (1 - q) + 1 = 1 / (1 - q) := by
    field_simp
    ring
  rw [den]
  field_simp

private theorem atGrid (q : ℝ) (positive : 0 < q) (below : q < 1) (guard : freshApprovalFloor ≤ q) :
    readAgreement (trustAt q) = (⌊q * (readingDenominator : ℝ)⌋ : ℚ) / readingDenominator := by
  have ge : guardPrecision ≤ trustAt q :=
    agreementMono.le_iff_le.mp (by rw [guardAtThreshold,agreementAt q positive below]; exact guard)
  rw [readAgreement,ChanceReading.down,effective,max_eq_right ge,agreementAt q positive below]

theorem nearGuard :
    trustAt (7999/10000) < guardPrecision ∧ guardPrecision < trustAt (8011/10000) ∧
    readAgreement (trustAt (7999/10000)) = 4/5 ∧ readAgreement (trustAt (8011/10000)) = 801/1000 := by
  have lo : trustAt (7999/10000) < guardPrecision := by
    apply agreementMono.lt_iff_lt.mp
    rw [agreementAt _ (by norm_num) (by norm_num),guardAtThreshold]
    norm_num [freshApprovalFloor]
  have hi : guardPrecision < trustAt (8011/10000) := by
    apply agreementMono.lt_iff_lt.mp
    rw [agreementAt _ (by norm_num) (by norm_num),guardAtThreshold]
    norm_num [freshApprovalFloor]
  refine ⟨lo,hi,readAgreementAtGuard _ lo.le,?_⟩
  rw [atGrid _ (by norm_num) (by norm_num) (by norm_num [freshApprovalFloor])]
  norm_num [ChanceReading.denominator,readingDenominator]

theorem nearMark :
    atMark (trustAt (5599/10000)) = true ∧ atMark (trustAt (5605/10000)) = false ∧
    readAgreement (trustAt (5599/10000)) = 4/5 ∧
    (⌊(5605/10000 : ℝ) * (readingDenominator : ℝ)⌋ : ℚ) / readingDenominator = 14/25 := by
  have lo : trustAt (5599/10000) ≤ guardPrecision := by
    apply agreementMono.le_iff_le.mp
    rw [agreementAt _ (by norm_num) (by norm_num),guardAtThreshold]
    norm_num [freshApprovalFloor]
  refine ⟨?_,?_,readAgreementAtGuard _ lo,?_⟩
  · rw [atMarkExact,agreementAt _ (by norm_num) (by norm_num)]
    norm_num [faultMark]
  · rw [atMark,decide_eq_false_iff_not,agreementAt (5605/10000) (by norm_num) (by norm_num)]
    norm_num [faultMark]
  · norm_num [ChanceReading.denominator,readingDenominator]

end ReadingExamples

namespace EndExamples
open LifecycleClick (seen first second run_two run_failed_fill state)

theorem passingEndsDelivered (x : LifecycleStart.StartInput) (q : String) :
    compare (seen x) (second x q) (Streak.history 8) .stop = .inl .done :=
  deliveredChoice _ _ _ _ (run_two x q).2.2.2.2.2.2

private theorem failedMenu (x : LifecycleStart.StartInput) (q : String) :
    LifecycleClick.actions (seen x) (SituatedMove.Example.bad x q) = {.attemptFill "initial",.stop} := by
  rw [SituatedMove.Example.bad,SituatedMove.Example.v,(run_failed_fill x q).1]
  exact SituatedMove.Example.typedMenu _ _ _ _

theorem failedAtAllowance (x : LifecycleStart.StartInput) (q : String) :
    namedAtAllowance (seen x) (SituatedMove.Example.bad x q) = .inr instructionsFault := by
  have offered := (SituatedMove.returned _ _ _ _ _ (SituatedMove.Example.failed x q (by decide : 2 ≤ 4))).2.2.1
  apply namedAllowanceFault _ _ ((SituatedPlanFuel.exitReturn _ _).mpr offered)
  change writeMenu (seen x) (SituatedMove.Example.bad x q) = ∅
  simp [writeMenu,failedMenu]

/-- The failed fill still has a raw attempt offer. The allowance can
return the fault because this attempt loses to stop. -/
theorem failedStillOffered (x : LifecycleStart.StartInput) (q : String) :
    Action.attemptFill "initial" ∈ LifecycleClick.actions (seen x) (SituatedMove.Example.bad x q) := by
  rw [failedMenu]
  simp

theorem typedAtAllowance (x : LifecycleStart.StartInput) (q : String) :
    ∃ ties, namedAtAllowance (seen x) (first x q) = .inl (.attempt "initial" ties) := by
  have menu : LifecycleClick.actions (seen x) (first x q) = {.attemptFill "initial",.stop} := by
    rw [(run_two x q).2.1]
    exact SituatedMove.Example.typedMenu _ _ _ _
  have half : "initial" ∈ SituatedHandOver.attempts (seen x) (first x q) := by
    rw [(run_two x q).2.1]
    apply SituatedHandOver.halfIn
    · simpa only [(run_two x q).2.1] using (show .attemptFill "initial" ∈ LifecycleClick.actions (seen x) (first x q) by rw [menu]; simp)
    · rfl
    · rfl
  obtain ⟨id,exit,_,mem⟩ := SituatedPlanFuel.exitAttempt _ _ ⟨_,half⟩
  rw [menu] at mem
  simp at mem
  subst id
  exact ⟨_,namedAllowanceAttempt _ _ _ _ exit⟩

private def wantsWrite (x : LifecycleStart.StartInput) :=
  state x .untyped (1/2) [.noneFits "initial" x.text.contentHash "author" "no fit"]

theorem writingAtAllowance (x : LifecycleStart.StartInput) :
    namedAtAllowance (seen x) (wantsWrite x) =
      .inl (.returned (SituatedMove.reasons (wantsWrite x))) := by
  have menu : LifecycleClick.actions (seen x) (wantsWrite x) = {.writePattern "initial",.stop} := by
    simp [LifecycleClick.actions,LifecycleClick.menu,LifecycleClick.offer,LifecycleClick.typingKeys,
      LifecycleClick.fullInHand,LifecycleClick.fitsInHand,LifecycleClick.needsWrite,LifecycleClick.settled,
      LifecycleFirstFit.facts,LifecyclePlanBoundary.creditedRows,LifecycleHoleContext.held,
      LifecycleHoleContext.Filled,LifecycleClick.canFill,LifecycleHoleWork.CanWork,LifecycleHoleRows.Available,
      wantsWrite,state,seen,LifecycleStart.start,LifecycleStart.row,Finset.subset_iff,Finset.pair_comm]
  apply namedAllowanceWrite _ _ "initial"
  · apply (SituatedPlanFuel.exitReturn _ _).mpr
    ext i
    simp [SituatedHandOver.attempts,menu]
  · rw [menu]; simp

end EndExamples

end
end DarkTower.WarMachine.LifecycleTrustChoice
