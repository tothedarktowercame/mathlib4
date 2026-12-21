import DarkTower.AIF.KindsLevelRecordOfRun
import DarkTower.AIF.RationalCheckKindsExample
import DarkTower.AIF.RationalCheckLevels

/-!
# Executable composition of kinds and lower-level checks

Diagram queue DQ11, criterion r56 Q4.  The semantic coupling between the
upper kinds record and the lower runs is `KindsStackInput`; its theorem
constructs a valid `KindsStackRecord`.  This module supplies the executable
companion used by a producer: the upper record must pass `checkKinds`, and
every stored lower record must pass its existing `QRecLevel` check.

`checkKindsWithLower_sound` attributes the two results separately: the upper
Boolean is sound for `KindsValid`, and each lower Boolean is sound for that
lower level's `Valid`.  The exact descent, ascent, linked-vector and outside-
vector equations remain the hypotheses of `KindsStackInput`; they are not
silently replaced by another approximate checker here.

The worked composition reuses the informative two-kind record whose
likelihood changes its state estimate.  It passes with valid smallest lower
records.  Replacing one lower record by the existing learned-count falsifier
makes the composed check false while leaving the upper kinds record fixed.

## Declared

* This is the executable composition of existing certified checks, not a
  second rational encoding of the coupling equations.
* The worked lower records have one state.  The upper record retains its two
  states, two kinds, informative likelihood and tight tolerance.
-/

namespace DarkTower.AIF

set_option linter.unusedSectionVars false

/-- The upper kinds clauses and all stored lower records pass their existing
rational checks. -/
def QKindsWithLower {nS₁ nK : ℕ} {nOk : Fin nK → ℕ}
    {nS nO nP nU H : ℕ} {rl : RecLevel nS₁} (q : QRecLevel rl)
    (R : QTrialRecord nP nS nO nU H) (k : QKindTables nK nOk nS nO)
    (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO))
    (P : QTrialPrecision nK) (kc : QKindCountTables nK nOk nS)
    (certs : QTrialKindsCert nK nOk nS H)
    (lower : Fin (H + 1) → Option q.QRec)
    (δ δl B : ℚ) (n : ℕ) (ε δLower δlLower : ℚ) (nLower : ℕ) : Prop :=
  QKindsValid R k kt P kc certs δ δl B n ε ∧
    ∀ t L, lower t = some L → q.QValid L δLower δlLower nLower

instance {nS₁ nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
    {rl : RecLevel nS₁} (q : QRecLevel rl)
    (R : QTrialRecord nP nS nO nU H) (k : QKindTables nK nOk nS nO)
    (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO))
    (P : QTrialPrecision nK) (kc : QKindCountTables nK nOk nS)
    (certs : QTrialKindsCert nK nOk nS H) (lower : Fin (H + 1) → Option q.QRec)
    (δ δl B : ℚ) (n : ℕ) (ε δLower δlLower : ℚ) (nLower : ℕ) :
    Decidable (QKindsWithLower q R k kt P kc certs lower δ δl B n ε
      δLower δlLower nLower) := by
  unfold QKindsWithLower
  infer_instance

/-- The executable conjunction. -/
def checkKindsWithLower {nS₁ nK : ℕ} {nOk : Fin nK → ℕ}
    {nS nO nP nU H : ℕ} {rl : RecLevel nS₁} (q : QRecLevel rl)
    (R : QTrialRecord nP nS nO nU H) (k : QKindTables nK nOk nS nO)
    (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO))
    (P : QTrialPrecision nK) (kc : QKindCountTables nK nOk nS)
    (certs : QTrialKindsCert nK nOk nS H) (lower : Fin (H + 1) → Option q.QRec)
    (δ δl B : ℚ) (n : ℕ) (ε δLower δlLower : ℚ) (nLower : ℕ) : Bool :=
  decide (QKindsWithLower q R k kt P kc certs lower δ δl B n ε
    δLower δlLower nLower)

/-- Passing the composed check certifies the upper kinds node and every
stored lower node, each at the tolerance established by its own checker. -/
theorem checkKindsWithLower_sound {nS₁ nK : ℕ} {nOk : Fin nK → ℕ}
    {nS nO nP nU H : ℕ} {rl : RecLevel nS₁} {q : QRecLevel rl}
    {R : QTrialRecord nP nS nO nU H} {k : QKindTables nK nOk nS nO}
    {kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO)}
    {P : QTrialPrecision nK} {kc : QKindCountTables nK nOk nS}
    {certs : QTrialKindsCert nK nOk nS H} {lower : Fin (H + 1) → Option q.QRec}
    {δ δl B ε δLower δlLower : ℚ} {n nLower : ℕ}
    (h : checkKindsWithLower q R k kt P kc certs lower δ δl B n ε
      δLower δlLower nLower = true) :
    R.toReal.KindsValid k.toReal (fun t => (kt t).map QKindTables.toReal)
        P.toReal kc.toReal (ε : ℝ) ∧
      ∀ t L, lower t = some L → rl.Valid (q.toReal L) (3 * (δLower : ℝ)) := by
  obtain ⟨hu, hl⟩ := of_decide_eq_true h
  refine ⟨?_, fun t L hL => q.sound L δLower δlLower nLower (hl t L hL)⟩
  obtain ⟨hrun, hkinds, hcounts⟩ := hu
  have hrunBool : R.checkRun (ε / 3) δl n = true := by
    simp [QTrialRecord.checkRun, hrun]
  have hrun' := R.checkRun_sound hrunBool
  refine {
    run := ?_
    kinds := QTrialKinds.sound hkinds
    counts := QTrialRecord.QKindCounts.sound R hcounts }
  convert hrun' using 1 <;> push_cast <;> ring

namespace QKindsStackCheckExample

open QKindsRunExample.TightInformative

abbrev lowerQ : QRecLevel (RecLevel.ofTrial 1 1 1 1 0) := QRecLevel.ofTrial 1 1 1 1 0

abbrev lowers : Fin 2 → Option lowerQ.QRec := fun _ => some QOneStep.record

abbrev badLowers : Fin 2 → Option lowerQ.QRec := fun t =>
  if t = 0 then some QOneStep.wrong else some QOneStep.record

/-- Known upper and lower behaviour passes together. -/
theorem check_composed :
    checkKindsWithLower lowerQ record table tables precision counts certs lowers
      δ δl B terms ε (1 / 100) (1 / 100) 4 = true := by
  decide +kernel

/-- The composed executable result has the two sound semantic parts. -/
theorem composed_sound :
    record.toReal.KindsValid table.toReal
        (fun t => (tables t).map QKindTables.toReal) precision.toReal counts.toReal (ε : ℝ) ∧
      ∀ t L, lowers t = some L →
        (RecLevel.ofTrial 1 1 1 1 0).Valid (lowerQ.toReal L) (3 / 100 : ℝ) := by
  convert checkKindsWithLower_sound check_composed using 1 <;> norm_num

/-- Falsifier: changing only one lower record to the known bad learned count
is refused by the composed check. -/
theorem check_badLower :
    checkKindsWithLower lowerQ record table tables precision counts certs badLowers
      δ δl B terms ε (1 / 100) (1 / 100) 4 = false := by
  decide +kernel

end QKindsStackCheckExample

end DarkTower.AIF
