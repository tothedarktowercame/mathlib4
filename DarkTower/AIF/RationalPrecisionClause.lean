import DarkTower.AIF.RationalPrecisionExact
import DarkTower.AIF.RationalPrecisionWalk
import DarkTower.AIF.RationalCheckTrial

/-! # Per-step first-root precision certificates

This clause is **sound, not complete**. A true first root need not have a
certificate when ê touches zero without crossing before a later crossing, or
when ê(β₀) = 0 but the exact table is not rank one: the exact route then fails
and no first cell containing β₀ can be clear. Engines must report both cases
as `:indeterminate`, never valid.

`QRunValid` remains part of the clause. Its residual ties the recorded
posteriors to the recorded β, which is separate from certifying where the
first root lies.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine

structure ExactTable (nP nF nG : ℕ) where
  fClass : Fin nP → Fin nF
  gClass : Fin nP → Fin nG
  fValue : Fin nF → Option ℚ
  gValue : Fin nG → ℚ
  W : Fin nF → Fin nG → ℚ

def ExactTable.toRoute {nP nF nG nS nO nU H : ℕ} (t : ExactTable nP nF nG)
    (s : QStepRecord nP nS nO nU H) : ExactRouteRecord nP nS nO nU H nF nG :=
  ⟨s, t.fClass, t.gClass, t.fValue, t.gValue, t.W⟩

inductive PrecisionCert (nP : ℕ) where
  | exact (nF nG : ℕ) (t : ExactTable nP nF nG)
  | walk (w : PrecisionWalk)

namespace QStepRecord

variable {nP nS nO nU H : ℕ} (s : QStepRecord nP nS nO nU H)

def certOk : PrecisionCert nP → ℚ → Prop
  | .exact _ _ t, _ => 0 < s.beta0 ∧ (t.toRoute s).Valid
  | .walk w, δβ => s.walkWithin w δβ

instance (c : PrecisionCert nP) (δβ : ℚ) : Decidable (s.certOk c δβ) := by
  cases c <;> simp only [certOk] <;> infer_instance

theorem certOk_sound {c : PrecisionCert nP} {δβ : ℚ} (h : s.certOk c δβ)
    (hδ : 0 ≤ δβ) :
    ∃ h0 : (0 : ℝ) < s.beta0, ∃ β' : PolicyPrecision.PolicyTemperature,
      PrecisionExists.IsFirstRoot s.toReal.precisionErrorAt ⟨s.beta0, h0⟩ β' ∧
      |(s.beta : ℝ) - β'.beta| ≤ (δβ : ℝ) := by
  cases c with
  | exact nF nG t =>
      rcases h with ⟨h0q, hv⟩
      have h0 : (0 : ℝ) < s.beta0 := by exact_mod_cast h0q
      have hb : s.beta = s.beta0 := (t.toRoute s).beta_eq hv
      have hbpos : (0 : ℝ) < s.beta := by exact_mod_cast (hb.symm ▸ h0q)
      refine ⟨h0, ⟨s.beta, hbpos⟩, ?_, ?_⟩
      · exact (t.toRoute s).isFirstRoot_beta0 hv h0
      · simp
        exact_mod_cast hδ
  | walk w =>
      obtain ⟨β', hr, hd⟩ := s.walkWithin_sound h
      exact ⟨by exact_mod_cast s.walkOk_beta0_pos h.1, β', hr, hd⟩

end QStepRecord

namespace QTrialRecord

variable {nP nS nO nU H : ℕ} (R : QTrialRecord nP nS nO nU H)

def QRunPrecision (certs : Fin (H + 1) → PrecisionCert nP) (δβ : ℚ) : Prop :=
  0 ≤ δβ ∧ ∀ t s, R.step t = some s → s.certOk (certs t) δβ

def QRunValidPrecise (δ δl : ℚ) (n : ℕ)
    (certs : Fin (H + 1) → PrecisionCert nP) (δβ : ℚ) : Prop :=
  R.QRunValid δ δl n ∧ R.QRunPrecision certs δβ

instance (certs : Fin (H + 1) → PrecisionCert nP) (δβ : ℚ) :
    Decidable (R.QRunPrecision certs δβ) := by unfold QRunPrecision; infer_instance

instance (δ δl : ℚ) (n : ℕ) (certs : Fin (H + 1) → PrecisionCert nP) (δβ : ℚ) :
    Decidable (R.QRunValidPrecise δ δl n certs δβ) := by
  unfold QRunValidPrecise; infer_instance

def checkRunPrecise (δ δl : ℚ) (n : ℕ)
    (certs : Fin (H + 1) → PrecisionCert nP) (δβ : ℚ) : Bool :=
  decide (R.QRunValidPrecise δ δl n certs δβ)

theorem runPrecise_sound {δ δl : ℚ} {n : ℕ}
    {certs : Fin (H + 1) → PrecisionCert nP} {δβ : ℚ}
    (h : R.QRunValidPrecise δ δl n certs δβ) :
    ∀ t s, R.step t = some s →
      ∃ h0 : (0 : ℝ) < s.beta0, ∃ β' : PolicyPrecision.PolicyTemperature,
        PrecisionExists.IsFirstRoot s.toReal.precisionErrorAt ⟨s.beta0, h0⟩ β' ∧
        |(s.beta : ℝ) - β'.beta| ≤ (δβ : ℝ) := by
  intro t s hs
  exact s.certOk_sound (h.2.2 t s hs) h.2.1

/-- The run clause refuses every negative tolerance, whatever the steps and
certificates (the exact arm alone would not read `δβ`). -/
theorem not_QRunPrecision_of_neg {certs : Fin (H + 1) → PrecisionCert nP} {δβ : ℚ}
    (hneg : δβ < 0) : ¬R.QRunPrecision certs δβ :=
  fun h => absurd h.1 (not_le.mpr hneg)

end QTrialRecord

namespace RationalPrecisionClauseFixtures

open QStepRecord RationalPrecisionWalkFixtures RationalPrecisionExactFixtures

theorem walk_accepts : settled.certOk (.walk passWalk) (1 / 1000) := by
  decide +kernel

theorem wide_refuses : ¬wideRecord.certOk (.walk wideWalk) (1 / 100) := by
  decide +kernel

def passTable : ExactTable 4 2 2 :=
  ⟨pass.fClass, pass.gClass, pass.fValue, pass.gValue, pass.W⟩

theorem exact_accepts : pass.step.certOk (.exact 2 2 passTable) 0 := by
  decide +kernel

def rankTwoTable : ExactTable 4 2 2 :=
  ⟨rankTwo.fClass, rankTwo.gClass, rankTwo.fValue, rankTwo.gValue, rankTwo.W⟩

theorem rankTwo_refuses : ¬rankTwo.step.certOk (.exact 2 2 rankTwoTable) 0 := by
  decide +kernel

/-- The walk arm refuses a negative tolerance on a walk it otherwise accepts. -/
theorem walk_negative_refuses : ¬settled.certOk (.walk passWalk) (-1) := by
  decide +kernel

end RationalPrecisionClauseFixtures

end DarkTower.AIF
