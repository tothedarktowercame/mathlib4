import DarkTower.WarMachine.TokenPreferenceSchedule

/-!
# The token preference read from the mission's record

The papers fix the FORM of the preference but not its SOURCE.  Friston et al.
2017 give the preference at future time τ as `U_τ = ln P(o_τ)`
(`refs/friston2017.txt:288-290`) and Da Costa et al. 2020 equation 44 writes
the risk summand with the preference `C` as a given logarithm term
(`refs/dacosta2020.txt:1418-1423`).  In both, the preference is supplied by
the modeller; neither paper says where its contents come from.  This module
therefore READS the token preference from the mission's record
(`RecordedPreference`) and REFUSES, with a named absence
(`PreferenceSpecAbsence`), when any part is missing or ill-formed.  There is
no arm that defaults a part: an absent or malformed part is a refusal, never
a value.

The pattern is `Proof2/TargetUniverse.lean`: recorded `Option`s, a named
absence type, an `Except`, an ok theorem, and one absent theorem per refusal.
The schedule form (`missionTokenSchedule`) is the smallest "the schedule
takes the spec from the record": the horizon and placement stay parameters,
exactly as `TokenPreferenceSchedule` declares them (the registry records
placement as unresolved), and no cost declaration is touched.

This module is a mathematical model, not a correspondence claim about the
live machine.
-/

namespace DarkTower.WarMachine.Proof2.TokenPreferenceAtMission

open DarkTower.WarMachine.TokenPreference
open DarkTower.WarMachine.TokenPreferenceSchedule

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The mission's record of a token preference: each field is exactly what
the record carries.  `none` is "records none" for `want`, `lam`, and `mu`;
`evidence` and `zeroed` are recorded finsets (possibly empty). -/
structure RecordedPreference (V : Type*) [Fintype V] [DecidableEq V] where
  /-- The recorded want-signature tokens, if any. -/
  want : Option (Finset V)
  /-- The recorded evidence tokens (possibly empty). -/
  evidence : Finset V
  /-- The recorded coverage scale, if any. -/
  lam : Option ℝ
  /-- The recorded evidence-presence scale, if any. -/
  mu : Option ℝ
  /-- The recorded ruled-zero outcome sets (possibly empty). -/
  zeroed : Finset (Finset V)

/-- The refusals, one per way the record can fail to determine a
`PreferenceSpec`.  Not a value. -/
inductive PreferenceSpecAbsence where
  /-- The record carries no want-signature. -/
  | noWant
  /-- The recorded want-signature is empty. -/
  | emptyWant
  /-- The record carries no coverage scale. -/
  | noLam
  /-- The recorded coverage scale is not positive. -/
  | lamNotPositive (l : ℝ)
  /-- The record carries no evidence-presence scale. -/
  | noMu
  /-- The recorded evidence-presence scale is negative. -/
  | muNegative (m : ℝ)
  /-- The recorded ruled-zero sets are everything: no outcome could carry
  mass. -/
  | zeroedIsEverything

/-- **The token preference from the record.**  Every missing or ill-formed
part is a named refusal; no part is ever defaulted. -/
noncomputable def missionTokenSpec (t : RecordedPreference V) :
    Except PreferenceSpecAbsence (PreferenceSpec V) := by
  classical
  exact match t.want with
  | none => .error .noWant
  | some w =>
    if hne : w.Nonempty then
      match t.lam with
      | none => .error .noLam
      | some l =>
        if hl : 0 < l then
          match t.mu with
          | none => .error .noMu
          | some m =>
            if hm : 0 ≤ m then
              if hz : t.zeroed ≠ Finset.univ then
                .ok ⟨w, hne, t.evidence, l, hl, m, hm, t.zeroed, hz⟩
              else .error .zeroedIsEverything
            else .error (.muNegative m)
        else .error (.lamNotPositive l)
    else .error .emptyWant

/-- **`missionTokenSpec_ok`.**  The ok arm is exactly what the record carries:
the spec's `want`, `lam`, and `mu` are the recorded ones, and `evidence` and
`zeroed` pass through unchanged — nothing is added, filtered, or defaulted. -/
theorem missionTokenSpec_ok (t : RecordedPreference V)
    {w : Finset V} (hne : w.Nonempty) {l : ℝ} (hl : 0 < l) {m : ℝ} (hm : 0 ≤ m)
    (hz : t.zeroed ≠ Finset.univ)
    (hw : t.want = some w) (hle : t.lam = some l) (hme : t.mu = some m) :
    missionTokenSpec t = .ok ⟨w, hne, t.evidence, l, hl, m, hm, t.zeroed, hz⟩ := by
  simp [missionTokenSpec, hw, hne, hle, hl, hme, hm, hz]

/-- The ok arm's fields ARE the recorded ones. -/
theorem missionTokenSpec_ok_fields (t : RecordedPreference V)
    (s : PreferenceSpec V) (h : missionTokenSpec t = .ok s) :
    t.want = some s.want ∧ t.lam = some s.lam ∧ t.mu = some s.mu ∧
      s.evidence = t.evidence ∧ s.zeroed = t.zeroed := by
  classical
  unfold missionTokenSpec at h
  cases hw : t.want <;> rw [hw] at h
  · simp at h
  · rename_i w
    dsimp only at h
    by_cases hne : w.Nonempty
    · rw [dif_pos hne] at h
      cases hle : t.lam <;> rw [hle] at h
      · dsimp only at h; simp at h
      · rename_i l
        dsimp only at h
        by_cases hl : 0 < l
        · rw [dif_pos hl] at h
          cases hme : t.mu <;> rw [hme] at h
          · dsimp only at h; simp at h
          · rename_i m
            dsimp only at h
            by_cases hm : 0 ≤ m
            · rw [dif_pos hm] at h
              by_cases hz : t.zeroed ≠ Finset.univ
              · rw [dif_pos hz] at h
                cases h
                refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | assumption | rfl
              · rw [dif_neg hz] at h; simp at h
            · rw [dif_neg hm] at h; simp at h
        · rw [dif_neg hl] at h; simp at h
    · rw [dif_neg hne] at h; simp at h

/-! ### The refusals, one per absence constructor -/

/-- A record with no want-signature is refused, by name. -/
theorem missionTokenSpec_absent_noWant (t : RecordedPreference V)
    (h : t.want = none) : missionTokenSpec t = .error .noWant := by
  simp [missionTokenSpec, h]

/-- A record whose want-signature is empty is refused, by name.  Absent is
not empty, and empty is not accepted: the two refusals differ. -/
theorem missionTokenSpec_absent_emptyWant (t : RecordedPreference V)
    (h : t.want = some ∅) : missionTokenSpec t = .error .emptyWant := by
  simp [missionTokenSpec, h]

/-- A record with a nonempty want but no coverage scale is refused. -/
theorem missionTokenSpec_absent_noLam (t : RecordedPreference V)
    {w : Finset V} (hne : w.Nonempty)
    (hw : t.want = some w) (hl : t.lam = none) :
    missionTokenSpec t = .error .noLam := by
  simp [missionTokenSpec, hw, hne, hl]

/-- A record whose coverage scale is not positive is refused, with the
offending scale named. -/
theorem missionTokenSpec_absent_lamNotPositive (t : RecordedPreference V)
    {w : Finset V} (hne : w.Nonempty) {l : ℝ} (hl : ¬ 0 < l)
    (hw : t.want = some w) (hle : t.lam = some l) :
    missionTokenSpec t = .error (.lamNotPositive l) := by
  simp [missionTokenSpec, hw, hne, hle, hl]

/-- A record with a positive coverage scale but no evidence-presence scale is
refused. -/
theorem missionTokenSpec_absent_noMu (t : RecordedPreference V)
    {w : Finset V} (hne : w.Nonempty) {l : ℝ} (hl : 0 < l)
    (hw : t.want = some w) (hle : t.lam = some l) (hm : t.mu = none) :
    missionTokenSpec t = .error .noMu := by
  simp [missionTokenSpec, hw, hne, hle, hl, hm]

/-- A record whose evidence-presence scale is negative is refused, with the
offending scale named. -/
theorem missionTokenSpec_absent_muNegative (t : RecordedPreference V)
    {w : Finset V} (hne : w.Nonempty) {l : ℝ} (hl : 0 < l) {m : ℝ} (hm : ¬ 0 ≤ m)
    (hw : t.want = some w) (hle : t.lam = some l) (hme : t.mu = some m) :
    missionTokenSpec t = .error (.muNegative m) := by
  simp [missionTokenSpec, hw, hne, hle, hl, hme, hm]

/-- A record that rules every outcome zero is refused: `preference` would
have no outcome left to place mass on, and `waitingMember` would divide by
zero.  `PreferenceSpec.zeroed_proper` is the stated hypothesis that rules
this out; here the refusal IS that hypothesis failing. -/
theorem missionTokenSpec_absent_zeroedIsEverything (t : RecordedPreference V)
    {w : Finset V} (hne : w.Nonempty) {l : ℝ} (hl : 0 < l) {m : ℝ} (hm : 0 ≤ m)
    (hw : t.want = some w) (hle : t.lam = some l) (hme : t.mu = some m)
    (hz : t.zeroed = Finset.univ) :
    missionTokenSpec t = .error .zeroedIsEverything := by
  simp [missionTokenSpec, hw, hne, hle, hl, hme, hm, hz]

/-! ### The schedule takes the spec from the record -/

/-- **The schedule whose spec is the record's spec.**  Horizon and placement
stay parameters (the registry records placement as unresolved); the spec is
`missionTokenSpec t`, and every refusal propagates unchanged. -/
noncomputable def missionTokenSchedule (t : RecordedPreference V) (horizon : ℕ)
    (placement : Placement) : Except PreferenceSpecAbsence (PreferenceSchedule V) :=
  (missionTokenSpec t).map (fun s => ⟨s, horizon, placement⟩)

/-- On the ok arm the schedule IS the recorded spec at the given horizon and
placement. -/
theorem missionTokenSchedule_ok (t : RecordedPreference V)
    {w : Finset V} (hne : w.Nonempty) {l : ℝ} (hl : 0 < l) {m : ℝ} (hm : 0 ≤ m)
    (hz : t.zeroed ≠ Finset.univ)
    (hw : t.want = some w) (hle : t.lam = some l) (hme : t.mu = some m)
    (horizon : ℕ) (placement : Placement) :
    missionTokenSchedule t horizon placement =
      .ok ⟨⟨w, hne, t.evidence, l, hl, m, hm, t.zeroed, hz⟩, horizon, placement⟩ := by
  simp [missionTokenSchedule, Except.map,
    missionTokenSpec_ok t hne hl hm hz hw hle hme]

/-- On the ok arm the schedule's `spec` is `missionTokenSpec t`: the schedule
takes its spec from the record and from nowhere else. -/
theorem missionTokenSchedule_spec (t : RecordedPreference V) (horizon : ℕ)
    (placement : Placement) (sch : PreferenceSchedule V)
    (h : missionTokenSchedule t horizon placement = .ok sch) :
    ∃ s : PreferenceSpec V, missionTokenSpec t = .ok s ∧ sch.spec = s := by
  unfold missionTokenSchedule at h
  cases hs : missionTokenSpec t with
  | error e => rw [hs] at h; simp [Except.map] at h
  | ok s =>
    rw [hs] at h
    simp only [Except.map, Except.ok.injEq] at h
    subst h
    exact ⟨s, rfl, rfl⟩

/-- Every refusal propagates to the schedule unchanged. -/
theorem missionTokenSchedule_absent (t : RecordedPreference V) (horizon : ℕ)
    (placement : Placement) (e : PreferenceSpecAbsence)
    (h : missionTokenSpec t = .error e) :
    missionTokenSchedule t horizon placement = .error e := by
  simp [missionTokenSchedule, Except.map, h]

/-! ### Bad cases: missing and empty wants are refused on `Fin 3` -/

/-- A record on `Fin 3` whose want-signature is present but EMPTY. -/
def emptyWantRecord : RecordedPreference (Fin 3) :=
  ⟨some ∅, ∅, some 1, some 1, ∅⟩

/-- A record on `Fin 3` with NO want-signature. -/
def noWantRecord : RecordedPreference (Fin 3) :=
  ⟨none, ∅, some 1, some 1, ∅⟩

/-- The empty want is refused with `emptyWant`, and no spec is returned. -/
theorem emptyWant_refused :
    missionTokenSpec emptyWantRecord = .error .emptyWant
    ∧ ¬ ∃ s : PreferenceSpec (Fin 3), missionTokenSpec emptyWantRecord = .ok s := by
  refine ⟨?_, ?_⟩
  · simp [missionTokenSpec, emptyWantRecord]
  · rw [missionTokenSpec_absent_emptyWant emptyWantRecord rfl]
    simp

/-- The absent want is refused with `noWant`, and no spec is returned.  The
two refusals differ: absent is not empty. -/
theorem noWant_refused :
    missionTokenSpec noWantRecord = .error .noWant
    ∧ (¬ ∃ s : PreferenceSpec (Fin 3), missionTokenSpec noWantRecord = .ok s)
    ∧ PreferenceSpecAbsence.noWant ≠ PreferenceSpecAbsence.emptyWant := by
  refine ⟨?_, ?_, by intro h; cases h⟩
  · simp [missionTokenSpec, noWantRecord]
  · rw [missionTokenSpec_absent_noWant noWantRecord rfl]
    simp

#print axioms RecordedPreference
#print axioms PreferenceSpecAbsence
#print axioms missionTokenSpec
#print axioms missionTokenSpec_ok
#print axioms missionTokenSpec_ok_fields
#print axioms missionTokenSpec_absent_noWant
#print axioms missionTokenSpec_absent_emptyWant
#print axioms missionTokenSpec_absent_noLam
#print axioms missionTokenSpec_absent_lamNotPositive
#print axioms missionTokenSpec_absent_noMu
#print axioms missionTokenSpec_absent_muNegative
#print axioms missionTokenSpec_absent_zeroedIsEverything
#print axioms missionTokenSchedule
#print axioms missionTokenSchedule_ok
#print axioms missionTokenSchedule_spec
#print axioms missionTokenSchedule_absent
#print axioms emptyWant_refused
#print axioms noWant_refused

end DarkTower.WarMachine.Proof2.TokenPreferenceAtMission
