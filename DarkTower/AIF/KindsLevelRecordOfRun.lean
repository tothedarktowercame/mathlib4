import DarkTower.AIF.KindsRecordOfRun
import DarkTower.AIF.LevelRecordOfRun

/-!
# A recorded level below a trial with kinds

Diagram queue DQ11, criterion r56 Q4.  `RunRecord` defines the record shape
for a kinds node above any recorded lower level.  This module proves the
composition theorem: a valid upper kinds record, one recorded lower run at
each stored upper step, a linked vector read from those lower estimates, and
the remaining vectors supplied from outside give a valid stacked record.

`KindsStackInput` lists the run-side facts used by the theorem.  It does not
hide an existence premise: the lower runs are supplied explicitly, and
`LevelRecorded.exists_records` constructs their records.  `stackKinds_exists_valid`
then constructs the whole stack record and proves it valid at tolerance zero.

The linked kind and every outside kind share the upper record's own masks and
vectors.  Thus an unrelated lower estimate or outside vector cannot satisfy
the relation.

## Declared

* The theorem is generic in the meanings and outcome types of the kinds.
  Completion, relevance/pending, ready gain and stopping station are producer
  labels, not fixed here.
* At least one kind is required because the record names one linked kind.
* Cross-kind semantic rules, such as a stopped completion requiring a station,
  are not part of this structural composition theorem.
* The theorem constructs a semantic record.  The executable composition of
  the already certified lower and upper checks is in `RationalCheckKindsLevels`.
-/

namespace DarkTower.AIF

open scoped BigOperators

set_option linter.unusedSectionVars false

variable {nS₁ : ℕ} {lower : Level (Fin nS₁)} {rl : RecLevel nS₁}
  (W : LevelRecorded lower rl)
  {nK : ℕ} {nOk : Fin nK → ℕ} {nP nS nO nU H : ℕ} [NeZero nK]

/-- Run-side data joining a valid upper kinds record to one lower run per
stored upper step.  Other kinds are supplied from outside the pair. -/
structure KindsStackInput
    (U : KindsTrialRecord nK nOk nP nS nO nU H) (linked : Fin nK)
    (link : Fin (nOk linked) → Fin nS₁ → ℝ) where
  lowerState : Fin (H + 1) → lower.State
  lowerHanded : Fin (H + 1) → HandedDown (Fin nS₁)
  lowerRun : ∀ t, lower.Run (lowerState t) (lowerHanded t)
  lower_ok : ∀ t, t ≤ U.record.stop → W.Ok (lowerRun t)
  link_dist : ∀ o, IsDist 0 (link o)
  /-- The lower run was handed the linked marginal of the upper prediction. -/
  descend : ∀ t d, t ≤ U.record.stop →
    (if h : t.val = 0 then (U.record.step t).bind fun r => r.handedFirst
      else (U.record.step ⟨t.val - 1, by omega⟩).bind fun r => r.handedDown) = some d →
    ∀ s, (lowerHanded t).first.p s =
      ∑ o, link (U.table.whole o linked) s * d o
  handed_some : ∀ t, t ≤ U.record.stop →
    (if h : t.val = 0 then (U.record.step t).bind fun r => r.handedFirst
      else (U.record.step ⟨t.val - 1, by omega⟩).bind fun r => r.handedDown).isSome
  /-- The linked kind is exactly the lower run's estimate. -/
  linked_received : ∀ t k', t ≤ U.record.stop → U.tables t = some k' →
    k'.rcvK linked = true ∧
      ∀ o, k'.vecK linked o = ∑ s, link o s * lower.estimate (lowerRun t) s
  /-- Optional outside vectors, one for every kind other than `linked`. -/
  outside : (t : Fin (H + 1)) → (m : Fin nK) → Option (Fin (nOk m) → ℝ)
  outside_received : ∀ t m k', m ≠ linked → U.tables t = some k' →
    ((outside t m).isSome ↔ k'.rcvK m = true) ∧
      ∀ v, outside t m = some v → k'.vecK m = v
  /-- Consecutive lower runs use the state left by the preceding run. -/
  lowerState_next : ∀ (t : Fin (H + 1)) (ht : t.val < H)
    (ht' : (⟨t.val + 1, by omega⟩ : Fin (H + 1)) ≤ U.record.stop),
    lowerState ⟨t.val + 1, by omega⟩ = lower.next (lowerRun t)

namespace KindsStackInput

variable {W} {U : KindsTrialRecord nK nOk nP nS nO nU H}
  {linked : Fin nK} {link : Fin (nOk linked) → Fin nS₁ → ℝ}

/-- The stacked record constructed from the upper record and the lower
records whose existence `LevelRecorded` supplies. -/
noncomputable def record (I : KindsStackInput W U linked link) :
    KindsStackRecord rl nK nOk nP nS nO nU H where
  upper := U
  lower := fun t => if ht : t ≤ U.record.stop then
    some (Classical.choose (W.exists_records (I.lowerRun t) (I.lower_ok t ht))) else none
  linked := linked
  link := link
  passed := fun t => if t ≤ U.record.stop then some (lower.estimate (I.lowerRun t)) else none
  outside := I.outside

/-- **A valid upper kinds record and recorded lower runs give a valid stacked
kinds record**, exactly. -/
theorem record_valid (I : KindsStackInput W U linked link) (hU : U.Valid 0) :
    (I.record : KindsStackRecord rl nK nOk nP nS nO nU H).Valid 0 := by
  classical
  let S := I.record
  refine {
    upper := hU
    link_dist := I.link_dist
    lower_iff := ?_
    passed_iff := ?_
    lower_valid := ?_
    descend := ?_
    handed_some := ?_
    ascend := ?_
    linked_received := ?_
    outside_received := ?_
    carried := ?_ }
  · intro t
    simp [S, record]
  · intro t
    simp [S, record]
  · intro t L hL
    simp only [S, record] at hL
    split at hL <;> rename_i ht
    · obtain rfl := Option.some.inj hL
      exact W.valid (I.lowerRun t) _
        (Classical.choose_spec (W.exists_records (I.lowerRun t) (I.lower_ok t ht)))
        (I.lower_ok t ht)
    · simp at hL
  · intro t L d hL hd
    simp only [S, record] at hL
    split at hL <;> rename_i ht
    · obtain rfl := Option.some.inj hL
      refine ⟨(I.lowerHanded t).first.p, W.handed (I.lowerRun t) _
        (Classical.choose_spec (W.exists_records (I.lowerRun t) (I.lower_ok t ht))), ?_⟩
      intro s
      rw [I.descend t d ht hd s]
      simp [record]
    · simp at hL
  · intro t ht
    exact I.handed_some t ht
  · intro t L hL
    simp only [S, record] at hL
    split at hL <;> rename_i ht
    · obtain rfl := Option.some.inj hL
      rw [W.passed (I.lowerRun t) _
        (Classical.choose_spec (W.exists_records (I.lowerRun t) (I.lower_ok t ht)))]
      simp [S, record, ht]
    · simp at hL
  · intro t x k' hx hk
    simp only [S, record] at hx
    split at hx <;> rename_i ht
    · obtain rfl := Option.some.inj hx
      obtain ⟨hr, hv⟩ := I.linked_received t k' ht hk
      change k'.rcvK linked = true ∧ ∀ o : Fin (nOk linked),
        |k'.vecK linked o - ∑ s, link o s * lower.estimate (I.lowerRun t) s| ≤ 0
      exact ⟨hr, fun o => by rw [hv o]; simp⟩
    · simp at hx
  · intro t m k' hm hk
    obtain ⟨hr, hv⟩ := I.outside_received t m k' hm hk
    exact ⟨hr, fun v hvo o => by rw [congrFun (hv v hvo) o]; simp⟩
  · intro t ht L L' hL hL'
    simp only [S, record] at hL hL'
    split at hL <;> rename_i htle
    · split at hL' <;> rename_i hnext
      · obtain rfl := Option.some.inj hL
        obtain rfl := Option.some.inj hL'
        exact W.carries (I.lowerRun t) (I.lowerRun ⟨t.val + 1, by omega⟩) _ _
          (I.lowerState_next t ht hnext)
          (Classical.choose_spec (W.exists_records (I.lowerRun t) (I.lower_ok t htle)))
          (Classical.choose_spec
            (W.exists_records (I.lowerRun ⟨t.val + 1, by omega⟩) (I.lower_ok _ hnext)))
      · simp at hL'
    · simp at hL

/-- The composition relation is inhabited for every upper record and family
of lower runs satisfying the stated run-side facts. -/
theorem stackKinds_exists_valid (I : KindsStackInput W U linked link) (hU : U.Valid 0) :
    ∃ S : KindsStackRecord rl nK nOk nP nS nO nU H, S.Valid 0 :=
  ⟨I.record, I.record_valid hU⟩

end KindsStackInput

end DarkTower.AIF
