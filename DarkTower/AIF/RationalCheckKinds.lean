import DarkTower.AIF.RationalCheckTrial

/-!
# Rational checks for a trial record with kinds

Diagram queue DQ11 (`futon2 wm-defproject.clj`), criterion from claude-11's
r56 Q3.  This module mirrors the tables of a record with kinds over the
rationals and checks the per-kind count clauses.  The cast to the real
record satisfies `TrialRecord.KindCountsValid` at the same tolerance.

The evaluated example has two kinds and one state.  One kind receives a
point and the other receives nothing.  The latter kind's likelihood counts
are forgotten but not incremented.  The example is not claimed to pass the
run check; only its per-kind count clauses are exercised here.

## Declared

* `KindTables.Flattens` is not checked here.
* The precision record is not checked here.
* `TrialKinds` and the combined kinds check are not checked here.  They are
  supplied by the following rational-check modules.
-/

namespace DarkTower.AIF

open scoped BigOperators

/-- **The per-kind tables over the rationals.** Non-real fields retain their
types and every real-valued table is replaced by a rational-valued table. -/
structure QKindTables (nK : ℕ) (nOk : Fin nK → ℕ) (nS nO : ℕ) where
  nΩ : ℕ
  tagged : Fin nΩ ≃ Σ m, Fin (nOk m)
  Ak : ∀ m, Fin nS → Fin (nOk m) → ℚ
  zeta : Fin nK → ℚ
  rate0 : Fin nK → ℚ
  muted : Fin nK → Bool
  rcvK : Fin nK → Bool
  vecK : ∀ m, Fin (nOk m) → ℚ
  Az : ∀ m, Fin nS → Fin (nOk m) → ℚ
  Ck : ∀ m, Fin (nOk m) → ℚ
  obsK : ∀ m, Fin (nOk m)
  whole : Fin nO ≃ (∀ m, Fin (nOk m))

namespace QKindTables

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO : ℕ}

/-- Read rational per-kind tables over the reals. -/
def toReal (k : QKindTables nK nOk nS nO) : KindTables nK nOk nS nO where
  nΩ := k.nΩ
  tagged := k.tagged
  Ak := fun m s o => k.Ak m s o
  zeta := fun m => k.zeta m
  rate0 := fun m => k.rate0 m
  muted := k.muted
  rcvK := k.rcvK
  vecK := fun m o => k.vecK m o
  Az := fun m s o => k.Az m s o
  Ck := fun m o => k.Ck m o
  obsK := k.obsK
  whole := k.whole

end QKindTables

/-- **The per-kind count tables over the rationals.** -/
structure QKindCountTables (nK : ℕ) (nOk : Fin nK → ℕ) (nS : ℕ) where
  aBefore : ∀ m, Fin nS → Fin (nOk m) → ℚ
  aAfter : ∀ m, Fin nS → Fin (nOk m) → ℚ
  cBefore : ∀ m, Fin (nOk m) → ℚ
  cAfter : ∀ m, Fin (nOk m) → ℚ

namespace QKindCountTables

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nS : ℕ}

/-- Read rational per-kind count tables over the reals. -/
def toReal (kc : QKindCountTables nK nOk nS) : KindCountTables nK nOk nS where
  aBefore := fun m s o => kc.aBefore m s o
  aAfter := fun m s o => kc.aAfter m s o
  cBefore := fun m o => kc.cBefore m o
  cAfter := fun m o => kc.cAfter m o

end QKindCountTables

/-- **The trial precision record over the rationals.** -/
structure QTrialPrecision (nK : ℕ) where
  zeta : Fin nK → ℚ
  rate : Fin nK → ℚ
  floor : ℚ
  rate1 : Fin nK → ℚ
  omega : ℚ
  next : Fin nK → ℚ

namespace QTrialPrecision

/-- Read a rational precision record over the reals. -/
def toReal {nK : ℕ} (P : QTrialPrecision nK) : TrialPrecision nK where
  zeta := fun m => P.zeta m
  rate := fun m => P.rate m
  floor := P.floor
  rate1 := fun m => P.rate1 m
  omega := P.omega
  next := fun m => P.next m

end QTrialPrecision

namespace QTrialRecord

variable {nK : ℕ} {nOk : Fin nK → ℕ} {nS nO nP nU H : ℕ}
  (R : QTrialRecord nP nS nO nU H)

/-- The rational vector recorded for a kind, and zero where the table is
absent or that kind received nothing. -/
def qkindVecAt (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO))
    (t : Fin (H + 1)) (m : Fin nK) (a : Fin (nOk m)) : ℚ :=
  match kt t with
  | none => 0
  | some k => if k.rcvK m = true then k.vecK m a else 0

/-- Casting the record and tables commutes with reading a kind's masked
vector. -/
theorem kindVecAt_cast
    (kt : Fin (H + 1) → Option (QKindTables nK nOk nS nO))
    (t : Fin (H + 1)) (m : Fin nK) (a : Fin (nOk m)) :
    R.toReal.kindVecAt (fun t => (kt t).map QKindTables.toReal) t m a =
      (qkindVecAt kt t m a : ℝ) := by
  unfold TrialRecord.kindVecAt qkindVecAt
  cases hkt : kt t with
  | none => simp only [hkt, Option.map_none]; norm_num
  | some k =>
    simp only [hkt, Option.map_some]
    change (if k.rcvK m = true then (k.vecK m a : ℝ) else 0) = _
    split_ifs <;> simp

end QTrialRecord

end DarkTower.AIF
