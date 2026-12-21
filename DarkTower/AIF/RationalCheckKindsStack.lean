import DarkTower.AIF.RationalCheckKindsLevels

/-!
# Executable coupling check for a stack whose upper node has kinds

The earlier `checkKindsWithLower` preserves and checks each node separately.
This module checks the crossing itself.  The preserved unit is the existing
`KindsStackRecord.Valid`; rational data are cast to reals, and the Boolean
checks descent, ascent, the linked kind, outside kinds, and consecutive lower
carry in addition to the two node checks.

## Declared

* The checker uses the same tolerance for the coupling equations and requires
  each lower checker's `3*δLower` bound to fit the requested stack tolerance.
* Retrieval and task-outcome meanings are separate contracts.
-/

namespace DarkTower.AIF

structure QKindsTrialRecord (nK : ℕ) (nOk : Fin nK → ℕ)
    (nP nS nO nU H : ℕ) where
  record : QTrialRecord nP nS nO nU H
  table : QKindTables nK nOk nS nO
  tables : Fin (H + 1) → Option (QKindTables nK nOk nS nO)
  precision : QTrialPrecision nK
  counts : QKindCountTables nK nOk nS
  certs : QTrialKindsCert nK nOk nS H

namespace QKindsTrialRecord

def toReal {nK : ℕ} {nOk : Fin nK → ℕ} {nP nS nO nU H : ℕ}
    (U : QKindsTrialRecord nK nOk nP nS nO nU H) :
    KindsTrialRecord nK nOk nP nS nO nU H where
  record := U.record.toReal
  table := U.table.toReal
  tables := fun t => (U.tables t).map QKindTables.toReal
  precision := U.precision.toReal
  counts := U.counts.toReal

def QValid {nK : ℕ} {nOk : Fin nK → ℕ} {nP nS nO nU H : ℕ}
    (U : QKindsTrialRecord nK nOk nP nS nO nU H)
    (δ δl B : ℚ) (n : ℕ) (ε : ℚ) : Prop :=
  QKindsValid U.record U.table U.tables U.precision U.counts U.certs δ δl B n ε

instance {nK : ℕ} {nOk : Fin nK → ℕ} {nP nS nO nU H : ℕ}
    (U : QKindsTrialRecord nK nOk nP nS nO nU H)
    (δ δl B : ℚ) (n : ℕ) (ε : ℚ) : Decidable (U.QValid δ δl B n ε) := by
  unfold QValid; infer_instance

theorem QValid.sound {nK : ℕ} {nOk : Fin nK → ℕ} {nP nS nO nU H : ℕ}
    {U : QKindsTrialRecord nK nOk nP nS nO nU H}
    {δ δl B ε : ℚ} {n : ℕ} (h : U.QValid δ δl B n ε) :
    U.toReal.Valid (ε : ℝ) :=
  checkKinds_sound (show checkKinds U.record U.table U.tables U.precision U.counts
    U.certs δ δl B n ε = true from decide_eq_true h)

end QKindsTrialRecord

structure QKindsStackRecord {nS₁ : ℕ} {below : RecLevel nS₁}
    (q : QRecLevel below) (nK : ℕ) (nOk : Fin nK → ℕ)
    (nP nS nO nU H : ℕ) where
  upper : QKindsTrialRecord nK nOk nP nS nO nU H
  lower : Fin (H + 1) → Option q.QRec
  linked : Fin nK
  link : Fin (nOk linked) → Fin nS₁ → ℚ
  passed : Fin (H + 1) → Option (Fin nS₁ → ℚ)
  outside : (t : Fin (H + 1)) → (m : Fin nK) → Option (Fin (nOk m) → ℚ)

namespace QKindsStackRecord

variable {nS₁ : ℕ} {below : RecLevel nS₁} {q : QRecLevel below}
  {nK : ℕ} {nOk : Fin nK → ℕ} {nP nS nO nU H : ℕ}
  (S : QKindsStackRecord q nK nOk nP nS nO nU H)

def toReal : KindsStackRecord below nK nOk nP nS nO nU H where
  upper := S.upper.toReal
  lower := fun t => (S.lower t).map q.toReal
  linked := S.linked
  link := fun o s => (S.link o s : ℝ)
  passed := fun t => (S.passed t).map castV
  outside := fun t m => (S.outside t m).map castV

def qhandedFor (t : Fin (H + 1)) : Option (Fin nO → ℚ) :=
  if h : t.val = 0 then (S.upper.record.step t).bind fun r => r.handedFirst
  else (S.upper.record.step ⟨t.val - 1, by omega⟩).bind fun r => r.handedDown

theorem handedFor_cast (t : Fin (H + 1)) :
    S.toReal.handedFor t = (S.qhandedFor t).map castV := by
  unfold KindsStackRecord.handedFor qhandedFor
  split_ifs
  · cases h : S.upper.record.step t <;>
      simp [toReal, QKindsTrialRecord.toReal, QTrialRecord.toReal, h, QStepRecord.toReal]
  · cases h : S.upper.record.step ⟨t.val - 1, by omega⟩ <;>
      simp [toReal, QKindsTrialRecord.toReal, QTrialRecord.toReal, h, QStepRecord.toReal]

def QValid (δ δl B : ℚ) (n : ℕ) (ε δLower δlLower : ℚ)
    (nLower : ℕ) : Prop :=
  S.upper.QValid δ δl B n ε ∧ 0 ≤ ε ∧ 0 ≤ δLower ∧ 3 * δLower = ε ∧
  (∀ o, QStepRecord.QDist ε (S.link o)) ∧
  (∀ t, (S.lower t).isSome = true ↔ t ≤ S.upper.record.stop) ∧
  (∀ t, (S.passed t).isSome = true ↔ t ≤ S.upper.record.stop) ∧
  (∀ t, ∀ L ∈ S.lower t, q.QValid L δLower δlLower nLower) ∧
  (∀ t, ∀ L ∈ S.lower t, ∀ d ∈ S.qhandedFor t, ∃ d₁ ∈ q.handed L,
    ∀ s, |d₁ s - ∑ o, S.link (S.upper.table.whole o S.linked) s * d o| ≤ ε) ∧
  (∀ t, t ≤ S.upper.record.stop → (S.qhandedFor t).isSome = true) ∧
  (∀ t, ∀ L ∈ S.lower t, S.passed t = q.passed L) ∧
  (∀ t, ∀ x ∈ S.passed t, ∀ k' ∈ S.upper.tables t,
    k'.rcvK S.linked = true ∧
      ∀ o, |k'.vecK S.linked o - ∑ s, S.link o s * x s| ≤ ε) ∧
  (∀ t m, m ≠ S.linked → ∀ k' ∈ S.upper.tables t,
    ((S.outside t m).isSome = true ↔ k'.rcvK m = true) ∧
      ∀ v ∈ S.outside t m, ∀ o, |k'.vecK m o - v o| ≤ ε) ∧
  (∀ t : Fin (H + 1), ∀ ht : t.val < H, ∀ L ∈ S.lower t,
    ∀ L' ∈ S.lower ⟨t.val + 1, by omega⟩, q.QCarries L L')

instance (δ δl B : ℚ) (n : ℕ) (ε δLower δlLower : ℚ) (nLower : ℕ) :
    Decidable (S.QValid δ δl B n ε δLower δlLower nLower) := by
  unfold QValid; infer_instance

def check (δ δl B : ℚ) (n : ℕ) (ε δLower δlLower : ℚ) (nLower : ℕ) : Bool :=
  decide (S.QValid δ δl B n ε δLower δlLower nLower)

theorem QValid.sound {δ δl B ε δLower δlLower : ℚ} {n nLower : ℕ}
    (h : S.QValid δ δl B n ε δLower δlLower nLower) :
    S.toReal.Valid (ε : ℝ) := by
  obtain ⟨hu, hε, hd, hde, hlink, hlower, hpassed, hlv, hdesc, hsome,
    hasc, hlinked, hout, hcarry⟩ := h
  have hLower : 3 * (δLower : ℝ) = (ε : ℝ) := by exact_mod_cast hde
  refine {
    upper := hu.sound
    link_dist := fun o => (hlink o).isDist
    lower_iff := fun t => ?_
    passed_iff := fun t => ?_
    lower_valid := fun t L hL => ?_
    descend := fun t L d hL hd' => ?_
    handed_some := fun t ht => ?_
    ascend := fun t L hL => ?_
    linked_received := fun t x k' hx hk => ?_
    outside_received := fun t m k' hm hk => ?_
    carried := fun t ht L L' hL hL' => ?_ }
  · change ((S.lower t).map q.toReal).isSome = true ↔ _
    rw [Option.isSome_map]
    exact hlower t
  · change ((S.passed t).map castV).isSome = true ↔ _
    rw [Option.isSome_map]
    exact hpassed t
  · obtain ⟨L', e, rfl⟩ := Option.map_eq_some_iff.mp hL
    rw [← hLower]
    exact q.sound L' δLower δlLower nLower (hlv t L' e)
  · obtain ⟨L', eL, rfl⟩ := Option.map_eq_some_iff.mp hL
    rw [handedFor_cast] at hd'
    obtain ⟨d', ed, rfl⟩ := QStepRecord.map_castV_eq_some hd'
    obtain ⟨d₁, ed₁, hb⟩ := hdesc t L' eL d' ed
    refine ⟨castV d₁, by rw [q.handed_cast, Option.mem_def.mp ed₁]; rfl, fun s => ?_⟩
    change |(d₁ s : ℝ) - ∑ o,
      (S.link (S.upper.table.whole o S.linked) s : ℝ) * (d' o : ℝ)| ≤ (ε : ℝ)
    exact_mod_cast hb s
  · rw [handedFor_cast, Option.isSome_map]; exact hsome t ht
  · obtain ⟨L', eL, rfl⟩ := Option.map_eq_some_iff.mp hL
    change (S.passed t).map castV = below.passed (q.toReal L')
    rw [q.passed_cast, hasc t L' eL]
  · obtain ⟨x', ex, rfl⟩ := QStepRecord.map_castV_eq_some hx
    obtain ⟨kq, ek, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨hr, hv⟩ := hlinked t x' ex kq ek
    refine ⟨hr, fun o => ?_⟩
    change |(kq.vecK S.linked o : ℝ) - ∑ s,
      (S.link o s : ℝ) * (x' s : ℝ)| ≤ (ε : ℝ)
    exact_mod_cast hv o
  · obtain ⟨kq, ek, rfl⟩ := Option.map_eq_some_iff.mp hk
    obtain ⟨hi, hv⟩ := hout t m hm kq ek
    refine ⟨?_, fun v hv' o => ?_⟩
    · change ((S.outside t m).map castV).isSome = true ↔ _
      rw [Option.isSome_map]
      exact hi
    · obtain ⟨vq, ev, rfl⟩ := QStepRecord.map_castV_eq_some hv'
      change |(kq.vecK m o : ℝ) - (vq o : ℝ)| ≤ (ε : ℝ)
      exact_mod_cast hv vq ev o
  · obtain ⟨Lq, eL, rfl⟩ := Option.map_eq_some_iff.mp hL
    obtain ⟨Lq', eL', rfl⟩ := Option.map_eq_some_iff.mp hL'
    exact q.carries_sound _ _ (hcarry t ht Lq eL Lq' eL')

theorem check_sound {δ δl B ε δLower δlLower : ℚ} {n nLower : ℕ}
    (h : S.check δ δl B n ε δLower δlLower nLower = true) :
    S.toReal.Valid (ε : ℝ) :=
  QValid.sound S (of_decide_eq_true h)

end QKindsStackRecord

end DarkTower.AIF
