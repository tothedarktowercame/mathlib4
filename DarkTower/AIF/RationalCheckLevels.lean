import DarkTower.AIF.RationalCheckTrial

/-!
# A check of the records of stacked levels over the rationals

Diagram queue DQ11 (`futon2 wm-defproject.clj`). `RationalCheckTrial` checks
the record of one trial. `RunRecord.StackRecord` is the record of a level
stacked on a level below, and `LevelRecordOfRun` proves every run of such a
stack has a valid one. This module gives a check of a stacked record that
can be run, built the way the record is built: from the check of the level
below.

* `QRecLevel rl`: **a level's records over the rationals, with a check
  proved sound.** How a rational record reads as a record of the level; the
  rational clauses, decidable, which imply validity at three times the
  tolerance; what the record was handed and passed up; its first-state
  counts; a decidable carry.
* `QRecLevel.ofTrial`: a trial, with `QTrialRecord` and its check.
* `QStackRecord q`, `QStackRecord.QValid`, `.sound`: **the stacked record
  and its clauses**, as `StackRecord.Valid`: the upper trial's check, the
  link a distribution in each row, a lower record and a passed-up vector
  exactly for the upper steps run, each lower record's check, descent,
  ascent, what the upper level received (a soft vector of the lower state's
  size, its kernel the link on the upper likelihood, its learning vector the
  link applied to it; `QRcv.readAs`), and the carry between lower records.
* `QRecLevel.stack`: **a stack of checked levels is a checked level.** So
  the check exists at any depth.
* `QRecLevel.check`, `check_sound`; `QRecLevel.checkTop`, `checkTop_sound`:
  the check of a level's record, and of the outermost level's, which also
  asks that it was handed nothing or its own first-state counts normalised
  (`RecLevel.TopValid`, claude-11 r50 Q6, r52 Q5). It is the one check to
  call on the outermost record, single-level (`check_oneTop`) or stacked.
* `QLevelsExample`: a two-level and a three-level record that pass as the top
  of a tower (`check_two`, `check_three`); refused: a lower record that was
  handed nothing (`check_twoNotHanded`), a link that is not a distribution
  (`check_twoBadLink`), and a three-level record with that fault two levels
  down (`check_threeBadBelow`).

## Two states

* `QTwoStateLevels`: **a two-level record with two states at each level, two
  upper outcomes and a link that is not the identity** (claude-11, r52 Q6),
  at tolerance 1/100. It passes as the outermost record (`check_rec`,
  `rec_topValid`). Refused: as the outermost record, one that started from a
  belief that is a distribution but not its counts' (`checkTop_recOther`; it
  passes the check of a level, `check_recOther`); a link that is not the one
  the numbers come from (`check_recLink`); a kernel that is not the link on
  the upper likelihood, the upper trial being consistent in itself
  (`check_recKernelUpper`, `check_recKernel`). The carry holds to the tables
  a record left and not to itself (`carries_recNext`, `not_carries_rec`).
  The numbers were generated, not typed: futon2
  `holes/labs/wm-contract/lean-gen/two_state_levels_gen.py`.

## Declared

* The `QLevelsExample` records have one state, one outcome, one policy and
  one step at every level; they exercise the stacking at depth three. The
  `QTwoStateLevels` records exercise the arithmetic at depth two. No worked
  record has three levels with two states.
* Every worked record has one step and no action at each level. So the
  carry between lower records inside one run, descent at a step after the
  first (through the prediction handed down at a turn), and the rollout of
  `G` at an upper level are not exercised by a worked stack.
* `recNext` is not the record of a run: it exercises the carry relation
  only.
* As `StackRecord`: the join is the one-kind link, over one indexed state
  type. The per-kind tables have no rational check.
* For a record of real size the kernel may be too slow to reduce the check;
  then it is run by evaluation, which is not a proof. The implication from
  the check to validity is always a theorem.
-/

namespace DarkTower.AIF

open scoped BigOperators

/-! ## Reading what was received as a soft vector of a given size -/

namespace QRcv

variable {nS nO : ℕ}

/-- What was received, read as a soft vector over `m` values: its kernel,
the vector and the outcome vector learning uses. None for an outcome, for
nothing, and for a soft vector of another size. -/
def readAs (m : ℕ) : QRcv nS nO →
    Option ((Fin nS → Fin m → ℚ) × (Fin m → ℚ) × (Fin nO → ℚ))
  | .soft n K _ ξ _ ℓ => if h : n = m then some (h ▸ (K, ξ, ℓ)) else none
  | .said _ => none
  | .nothing => none

theorem readAs_eq_some {m : ℕ} {rc : QRcv nS nO} {K : Fin nS → Fin m → ℚ} {ξ : Fin m → ℚ}
    {ℓ : Fin nO → ℚ} (h : rc.readAs m = some (K, ξ, ℓ)) :
    rc.toReal = .soft m (fun s ω => (K s ω : ℝ)) (castV ξ) (castV ℓ) := by
  cases rc with
  | said o => simp [readAs] at h
  | nothing => simp [readAs] at h
  | soft n K' lk ξ' lik ℓ' =>
    simp only [readAs] at h
    split_ifs at h with hn
    subst hn
    obtain ⟨rfl, rfl, rfl⟩ : K' = K ∧ ξ' = ξ ∧ ℓ' = ℓ := by simpa using h
    rfl

end QRcv

/-! ## A level's records over the rationals -/

/-- **The records of a level over the rationals, with a check proved
sound**: how a rational record reads as a record of the level, a decidable
check that implies validity at three times its tolerance, what the record
says it was handed and passed up, its first-state counts, and a decidable
carry between two records. -/
structure QRecLevel {nS : ℕ} (rl : RecLevel nS) where
  QRec : Type
  toReal : QRec → rl.Rec
  QValid : QRec → ℚ → ℚ → ℕ → Prop
  dec : ∀ R δ δl n, Decidable (QValid R δ δl n)
  sound : ∀ R δ δl n, QValid R δ δl n → rl.Valid (toReal R) (3 * (δ : ℝ))
  nonneg : ∀ R δ δl n, QValid R δ δl n → 0 ≤ δ
  handed : QRec → Option (Fin nS → ℚ)
  handed_cast : ∀ R, rl.handed (toReal R) = (handed R).map castV
  passed : QRec → Option (Fin nS → ℚ)
  passed_cast : ∀ R, rl.passed (toReal R) = (passed R).map castV
  dCounts : QRec → Fin nS → ℚ
  dCounts_cast : ∀ R s, rl.dCounts (toReal R) s = (dCounts R s : ℝ)
  QCarries : QRec → QRec → Prop
  decCarries : ∀ R R', Decidable (QCarries R R')
  carries_sound : ∀ R R', QCarries R R' → rl.Carries (toReal R) (toReal R')

attribute [instance] QRecLevel.dec QRecLevel.decCarries

namespace QTrialRecord

variable {nP nS nO nU H : ℕ}

/-- The carry between two trial records, over the rationals. -/
def QCarries (L L' : QTrialRecord nP nS nO nU H) : Prop :=
  (match L.wholeCounts, L'.wholeCounts with
    | some w, some w' => w'.aBefore = w.aAfter ∧ w'.cBefore = w.cAfter
    | _, _ => False) ∧
  (L'.dBefore = L.dAfter ∧ L'.eBefore = L.eAfter) ∧
  (L'.etaA = L.etaA ∧ L'.etaC = L.etaC ∧ L'.etaE = L.etaE) ∧
  (L'.omegaA = L.omegaA ∧ L'.omegaC = L.omegaC ∧ L'.omegaD = L.omegaD ∧
    L'.omegaE = L.omegaE) ∧
  L'.testBound = L.testBound

instance (L L' : QTrialRecord nP nS nO nU H) : Decidable (L.QCarries L') := by
  unfold QCarries
  cases L.wholeCounts <;> cases L'.wholeCounts <;> simp <;> infer_instance

theorem QCarries.sound {L L' : QTrialRecord nP nS nO nU H} (h : L.QCarries L') :
    L.toReal.Carries L'.toReal := by
  rcases hw : L.wholeCounts with _ | w
  · simp [QCarries, hw] at h
  rcases hw' : L'.wholeCounts with _ | w'
  · simp [QCarries, hw, hw'] at h
  simp only [QCarries, hw, hw', Option.some.injEq, true_and] at h
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩,
    ⟨b1, b2, b3⟩, ⟨c1, c2, c3, c4⟩, d⟩ := h
  refine ⟨⟨QTrialRecord.wholeToReal w, QTrialRecord.wholeToReal w', ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  all_goals simp only [QTrialRecord.toReal, hw, hw', Option.map_some,
    QTrialRecord.wholeToReal, a1, a2, a3, a4,
    b1, b2, b3, c1, c2, c3, c4, d]

end QTrialRecord

/-- **A trial's records over the rationals**: `QTrialRecord` with the trial
check. -/
def QRecLevel.ofTrial (nP nS nO nU H : ℕ) : QRecLevel (RecLevel.ofTrial nP nS nO nU H) where
  QRec := QTrialRecord nP nS nO nU H
  toReal := QTrialRecord.toReal
  QValid := fun R δ δl n => R.QValid δ δl n
  dec := fun _ _ _ _ => inferInstance
  sound := fun R _ _ _ h => R.check_sound (decide_eq_true h)
  nonneg := fun _ _ _ _ h => h.1.1
  handed := fun R => R.dHanded
  handed_cast := fun _ => rfl
  passed := fun R => R.smoothed 0
  passed_cast := fun _ => rfl
  dCounts := fun R => R.dBefore
  dCounts_cast := fun _ _ => rfl
  QCarries := QTrialRecord.QCarries
  decCarries := fun _ _ => inferInstance
  carries_sound := fun _ _ h => h.sound

/-! ## The record of a stacked level over the rationals -/

/-- **The record of a level stacked on the level `below`, over the
rationals.** As `StackRecord`. -/
structure QStackRecord {nS₁ : ℕ} {below : RecLevel nS₁} (q : QRecLevel below)
    (nP nS nO nU H : ℕ) where
  upper : QTrialRecord nP nS nO nU H
  lower : Fin (H + 1) → Option q.QRec
  link : Fin nO → Fin nS₁ → ℚ
  passed : Fin (H + 1) → Option (Fin nS₁ → ℚ)

namespace QStackRecord

variable {nS₁ : ℕ} {below : RecLevel nS₁} {q : QRecLevel below} {nP nS nO nU H : ℕ}
  (S : QStackRecord q nP nS nO nU H)

/-- The record read over the reals. -/
def toReal : StackRecord below nP nS nO nU H where
  upper := S.upper.toReal
  lower := fun t => (S.lower t).map q.toReal
  link := fun o s => (S.link o s : ℝ)
  passed := fun t => (S.passed t).map castV

/-- What the upper level handed down for upper step `t`. -/
def qhandedFor (t : Fin (H + 1)) : Option (Fin nO → ℚ) :=
  if h : t.val = 0 then (S.upper.step t).bind fun r => r.handedFirst
  else (S.upper.step ⟨t.val - 1, by omega⟩).bind fun r => r.handedDown

theorem handedFor_cast (t : Fin (H + 1)) :
    S.toReal.handedFor t = (S.qhandedFor t).map castV := by
  unfold StackRecord.handedFor qhandedFor
  split_ifs with h
  · show ((S.upper.step t).map QStepRecord.toReal).bind (fun r => r.handedFirst) = _
    cases S.upper.step t <;> rfl
  · show ((S.upper.step ⟨t.val - 1, by omega⟩).map QStepRecord.toReal).bind
      (fun r => r.handedDown) = _
    cases S.upper.step ⟨t.val - 1, by omega⟩ <;> rfl

/-- **The rational clauses of a stacked record**, as `StackRecord.Valid`. -/
def QValid (δ δl : ℚ) (n : ℕ) : Prop :=
  S.upper.QValid δ δl n ∧
  (∀ o, QStepRecord.QDist δ (S.link o)) ∧
  (∀ t, (S.lower t).isSome = true ↔ t ≤ S.upper.stop) ∧
  (∀ t, (S.passed t).isSome = true ↔ t ≤ S.upper.stop) ∧
  (∀ t, ∀ L ∈ S.lower t, q.QValid L δ δl n) ∧
  (∀ t, ∀ L ∈ S.lower t, ∀ d ∈ S.qhandedFor t, ∃ d₁ ∈ q.handed L,
    ∀ s, |d₁ s - ∑ o, S.link o s * d o| ≤ δ) ∧
  (∀ t, t ≤ S.upper.stop → (S.qhandedFor t).isSome = true) ∧
  (∀ t, ∀ L ∈ S.lower t, S.passed t = q.passed L) ∧
  (∀ t, ∀ x ∈ S.passed t, ∀ r₂ ∈ S.upper.step t,
    ∃ k ∈ (S.upper.rcv t).bind (QRcv.readAs nS₁), k.2.1 = x ∧
      (∀ s₂ s₁, |k.1 s₂ s₁ - ∑ o, r₂.A s₂ o * S.link o s₁| ≤ δ) ∧
      ∀ o, |k.2.2 o - ∑ s₁, S.link o s₁ * x s₁| ≤ δ) ∧
  (∀ t : Fin (H + 1), ∀ ht : t.val < H, ∀ L ∈ S.lower t,
    ∀ L' ∈ S.lower ⟨t.val + 1, by omega⟩, q.QCarries L L')

instance (δ δl : ℚ) (n : ℕ) : Decidable (S.QValid δ δl n) := by unfold QValid; infer_instance

/-- **A stacked record that passes the rational clauses is valid at three
times the tolerance.** -/
theorem QValid.sound {δ δl : ℚ} {n : ℕ} (h : S.QValid δ δl n) :
    S.toReal.Valid (3 * (δ : ℝ)) := by
  obtain ⟨hup, hlink, hlow, hpass, hlv, hdesc, hhs, hasc, hrcv, hcar⟩ := h
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hup.1.1
  have hle : (δ : ℝ) ≤ 3 * (δ : ℝ) := by linarith
  refine
    { upper := S.upper.check_sound (decide_eq_true hup)
      link_dist := fun o => (hlink o).isDist.mono hle
      lower_iff := fun t => ?_
      passed_iff := fun t => ?_
      lower_valid := fun t L hl => ?_
      descend := fun t L d hl hd => ?_
      handed_some := fun t ht => ?_
      ascend := fun t L hl => ?_
      received := fun t x r₂ hx hr => ?_
      carried := fun t ht L L' hl hl' => ?_ }
  · show ((S.lower t).map q.toReal).isSome = true ↔ _
    rw [Option.isSome_map]; exact hlow t
  · show ((S.passed t).map castV).isSome = true ↔ _
    rw [Option.isSome_map]; exact hpass t
  · obtain ⟨L', h1, rfl⟩ := Option.map_eq_some_iff.mp hl
    exact q.sound L' δ δl n (hlv t L' h1)
  · obtain ⟨L', h1, rfl⟩ := Option.map_eq_some_iff.mp hl
    rw [handedFor_cast] at hd
    obtain ⟨d', hd', rfl⟩ := QStepRecord.map_castV_eq_some hd
    obtain ⟨d₁, hd₁, hb⟩ := hdesc t L' h1 d' hd'
    refine ⟨castV d₁, by rw [q.handed_cast, Option.mem_def.mp hd₁]; rfl, fun s => ?_⟩
    have := hb s
    have hc : |(d₁ s : ℝ) - ∑ o, (S.link o s : ℝ) * (d' o : ℝ)| ≤ (δ : ℝ) := by
      exact_mod_cast this
    exact hc.trans hle
  · rw [handedFor_cast, Option.isSome_map]
    exact hhs t ht
  · obtain ⟨L', h1, rfl⟩ := Option.map_eq_some_iff.mp hl
    show (S.passed t).map castV = below.passed (q.toReal L')
    rw [q.passed_cast, hasc t L' h1]
  · obtain ⟨x', hx', rfl⟩ := QStepRecord.map_castV_eq_some hx
    obtain ⟨r₂', hr', rfl⟩ := S.upper.step_eq_some hr
    obtain ⟨⟨K, ξ, ℓ⟩, hk, e1, e2, e3⟩ := hrcv t x' hx' r₂' hr'
    obtain ⟨rc, hrc, hread⟩ := Option.bind_eq_some_iff.mp hk
    obtain rfl : ξ = x' := e1
    refine ⟨fun s ω => (K s ω : ℝ), castV ℓ, ?_, fun s₂ s₁ => ?_, fun o => ?_⟩
    · show (S.upper.rcv t).map QRcv.toReal = _
      rw [hrc]
      show some rc.toReal = _
      rw [QRcv.readAs_eq_some hread]
    · have := e2 s₂ s₁
      have hc : |(K s₂ s₁ : ℝ) - ∑ o, (r₂'.A s₂ o : ℝ) * (S.link o s₁ : ℝ)| ≤ (δ : ℝ) := by
        exact_mod_cast this
      exact hc.trans hle
    · have := e3 o
      have hc : |(ℓ o : ℝ) - ∑ s₁, (S.link o s₁ : ℝ) * (ξ s₁ : ℝ)| ≤ (δ : ℝ) := by
        exact_mod_cast this
      exact hc.trans hle
  · obtain ⟨L₀, h1, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨L₁, h2, rfl⟩ := Option.map_eq_some_iff.mp hl'
    exact q.carries_sound _ _ (hcar t ht L₀ h1 L₁ h2)

/-- The carry between two stacked records, over the rationals. -/
def QCarries (S S' : QStackRecord q nP nS nO nU H) : Prop :=
  S.upper.QCarries S'.upper ∧ S'.link = S.link ∧
    ∀ L ∈ S.lower S.upper.stop, ∀ L' ∈ S'.lower 0, q.QCarries L L'

instance (S S' : QStackRecord q nP nS nO nU H) : Decidable (S.QCarries S') := by
  unfold QCarries; infer_instance

theorem QCarries.sound {S S' : QStackRecord q nP nS nO nU H} (h : S.QCarries S') :
    S.toReal.Carries S'.toReal := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.sound, ?_, fun L L' hl hl' => ?_⟩
  · show (fun o s => ((S'.link o s : ℚ) : ℝ)) = fun o s => ((S.link o s : ℚ) : ℝ)
    rw [h2]
  · obtain ⟨L₀, e0, rfl⟩ := Option.map_eq_some_iff.mp hl
    obtain ⟨L₁, e1, rfl⟩ := Option.map_eq_some_iff.mp hl'
    exact q.carries_sound _ _ (h3 L₀ e0 L₁ e1)

end QStackRecord

/-- **A stacked level's records over the rationals**: the check of a stack
is built from the check of the level below. -/
def QRecLevel.stack {nS₁ : ℕ} {below : RecLevel nS₁} (q : QRecLevel below)
    (nP nS nO nU H : ℕ) : QRecLevel (below.stack nP nS nO nU H) where
  QRec := QStackRecord q nP nS nO nU H
  toReal := QStackRecord.toReal
  QValid := fun S δ δl n => S.QValid δ δl n
  dec := fun _ _ _ _ => inferInstance
  sound := fun _ _ _ _ h => h.sound
  nonneg := fun _ _ _ _ h => h.1.1.1
  handed := fun S => S.upper.dHanded
  handed_cast := fun _ => rfl
  passed := fun S => S.upper.smoothed 0
  passed_cast := fun _ => rfl
  dCounts := fun S => S.upper.dBefore
  dCounts_cast := fun _ _ => rfl
  QCarries := QStackRecord.QCarries
  decCarries := fun _ _ => inferInstance
  carries_sound := fun _ _ h => h.sound

namespace QRecLevel

variable {nS : ℕ} {rl : RecLevel nS} (q : QRecLevel rl)

/-- **The check of a level's record**: its rational clauses, decided. -/
def check (R : q.QRec) (δ δl : ℚ) (n : ℕ) : Bool := decide (q.QValid R δ δl n)

theorem check_sound {R : q.QRec} {δ δl : ℚ} {n : ℕ} (h : q.check R δ δl n = true) :
    rl.Valid (q.toReal R) (3 * (δ : ℝ)) :=
  q.sound R δ δl n (of_decide_eq_true h)

/-- The clauses of the outermost level's record: the level's, and either it
was handed nothing or what it was handed is its own first-state counts
normalised. -/
def QTopValid (R : q.QRec) (δ δl : ℚ) (n : ℕ) : Prop :=
  q.QValid R δ δl n ∧ (q.handed R = none ∨
    ∃ d ∈ q.handed R, ∀ s, |d s - q.dCounts R s / ∑ s', q.dCounts R s'| ≤ δ)

instance (R : q.QRec) (δ δl : ℚ) (n : ℕ) : Decidable (q.QTopValid R δ δl n) := by
  unfold QTopValid; infer_instance

/-- **The check of the topmost level's record.** -/
def checkTop (R : q.QRec) (δ δl : ℚ) (n : ℕ) : Bool := decide (q.QTopValid R δ δl n)

/-- **A topmost record that passes is valid as the top of a tower, at three
times the tolerance.** -/
theorem checkTop_sound {R : q.QRec} {δ δl : ℚ} {n : ℕ} (h : q.checkTop R δ δl n = true) :
    rl.TopValid (q.toReal R) (3 * (δ : ℝ)) := by
  obtain ⟨hv, hnone | ⟨d, hd, hs⟩⟩ := of_decide_eq_true h
  · exact ⟨q.sound R δ δl n hv, Or.inl (by rw [q.handed_cast, hnone]; rfl)⟩
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast q.nonneg R δ δl n hv
  refine ⟨q.sound R δ δl n hv, Or.inr ⟨castV d,
    by rw [q.handed_cast, Option.mem_def.mp hd]; rfl, fun s => ?_⟩⟩
  simp only [q.dCounts_cast]
  have := hs s
  have hc : |(d s : ℝ) - (q.dCounts R s : ℝ) / ∑ s', (q.dCounts R s' : ℝ)| ≤ (δ : ℝ) := by
    exact_mod_cast this
  exact hc.trans (by linarith)

end QRecLevel

/-! ## Records to run the check on -/

namespace QLevelsExample

/-- The one-step trial that read a soft vector, with its first-state belief
handed down. -/
def softHanded : QTrialRecord 1 1 1 1 0 := { QOneStep.soft with dHanded := some fun _ => 1 }

/-- The rational records of two levels, and of three. -/
abbrev two : QRecLevel ((RecLevel.ofTrial 1 1 1 1 0).stack 1 1 1 1 0) :=
  (QRecLevel.ofTrial 1 1 1 1 0).stack 1 1 1 1 0

abbrev three :
    QRecLevel (((RecLevel.ofTrial 1 1 1 1 0).stack 1 1 1 1 0).stack 1 1 1 1 0) :=
  two.stack 1 1 1 1 0

/-- **Two levels**: an upper trial of one step that read what the lower
trial passed up, over a lower trial of one step handed the upper prediction. -/
def twoRecord : two.QRec where
  upper := softHanded
  lower := fun _ => some QOneStep.handed
  link := fun _ _ => 1
  passed := fun _ => some fun _ => 1

/-- The same with a lower record that says nothing was handed down. -/
def twoNotHanded : two.QRec := { twoRecord with lower := fun _ => some QOneStep.record }

/-- The same with a link that is not a distribution. -/
def twoBadLink : two.QRec := { twoRecord with link := fun _ _ => 1 / 2 }

/-- **Three levels**: the same upper trial over the two-level record. -/
def threeRecord : three.QRec where
  upper := softHanded
  lower := fun _ => some twoRecord
  link := fun _ _ => 1
  passed := fun _ => some fun _ => 1

/-- Three levels whose middle level has the lower record that was not
handed anything. -/
def threeBadBelow : three.QRec := { threeRecord with lower := fun _ => some twoNotHanded }

/-- **A single-level record handed nothing passes the top check**: one rule
for the outermost record. -/
theorem check_oneTop :
    (QRecLevel.ofTrial 1 1 1 1 0).checkTop QOneStep.record (1 / 100) (1 / 100) 4 = true := by
  decide +kernel

/-- **A two-level record passes the check, as the top of a tower.** -/
theorem check_two : two.checkTop twoRecord (1 / 100) (1 / 100) 4 = true := by decide +kernel

/-- **A lower record that was not handed the upper prediction is refused.** -/
theorem check_twoNotHanded : two.check twoNotHanded (1 / 100) (1 / 100) 4 = false := by
  decide +kernel

/-- **A link that is not a distribution is refused.** -/
theorem check_twoBadLink : two.check twoBadLink (1 / 100) (1 / 100) 4 = false := by
  decide +kernel

/-- **A three-level record passes the check, as the top of a tower.** -/
theorem check_three : three.checkTop threeRecord (1 / 100) (1 / 100) 4 = true := by
  decide +kernel

/-- **A fault two levels down is refused at the top.** -/
theorem check_threeBadBelow : three.check threeBadBelow (1 / 100) (1 / 100) 4 = false := by
  decide +kernel

/-- The three-level record is valid as the top of a tower. -/
theorem threeRecord_topValid :
    (((RecLevel.ofTrial 1 1 1 1 0).stack 1 1 1 1 0).stack 1 1 1 1 0).TopValid
      (three.toReal threeRecord) (3 * ((1 / 100 : ℚ) : ℝ)) :=
  three.checkTop_sound check_three

end QLevelsExample

/-! ## Two levels with two states -/

namespace QTwoStateLevels

open QSoftTwoStates (v2)

/-- Two levels: a lower trial with two states and one outcome under an upper
trial with two states and two outcomes. -/
abbrev two2 : QRecLevel ((RecLevel.ofTrial 1 2 1 1 0).stack 1 2 2 1 0) :=
  (QRecLevel.ofTrial 1 2 1 1 0).stack 1 2 2 1 0

/-- The lower step of `rec`: two states, one outcome, handed its first-state belief. -/
def recLowerStep : QStepRecord 1 2 1 1 0 where
  step := 0
  A := fun _ _ => 1
  B := fun _ s s' => if s = s' then 1 else 0
  D := v2 (11 / 20) (9 / 20)
  W := fun _ _ => 0
  C := fun _ _ => 1
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ k => k.elim0
  obs := 0
  priorUnder := fun _ => some (v2 (11 / 20) (9 / 20))
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some (v2 (11 / 20) (9 / 20))
  F := fun _ => ⟨some 0, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (11 / 20) (9 / 20)
  action := none
  handedDown := none
  handedFirst := some fun _ => 1

/-- The lower trial of `rec`. -/
def recLower : QTrialRecord 1 2 1 1 0 where
  stop := 0
  step := fun _ => some recLowerStep
  rcv := fun _ => some (.said 0)
  logs := fun _ => ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
  smoothed := fun _ => some (v2 (11 / 20) (9 / 20))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 0
  testBound := 0
  wholeCounts := some {
    aBefore := fun _ _ => 1
    aAfter := fun s _ => v2 (31 / 20) (29 / 20) s
    cBefore := fun _ => 1
    cAfter := fun _ => 2 }
  dBefore := fun _ => 1
  dAfter := v2 (31 / 20) (29 / 20)
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := some (v2 (11 / 20) (9 / 20))

/-- The upper step of `rec`: two states, two outcomes. -/
def recUpperStep : QStepRecord 1 2 2 1 0 where
  step := 0
  A := fun s => if s = 0 then v2 (3 / 4) (1 / 4) else v2 (1 / 4) (3 / 4)
  B := fun _ s s' => if s = s' then 1 else 0
  D := v2 (1 / 2) (1 / 2)
  W := fun _ _ => 0
  C := fun _ _ => 1 / 2
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ k => k.elim0
  obs := 0
  priorUnder := fun _ => some (v2 (1 / 2) (1 / 2))
  FBefore := fun _ => some 0
  logEvidence := fun _ => some (-37719 / 50000)
  belief := fun _ => some (v2 (249143 / 500000) (250857 / 500000))
  F := fun _ => ⟨some (37719 / 50000), .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (249143 / 500000) (250857 / 500000)
  action := none
  handedDown := none
  handedFirst := some (v2 (1 / 2) (1 / 2))

/-- The upper trial of `rec`: it read what the lower trial passed up. -/
def recUpper : QTrialRecord 1 2 2 1 0 where
  stop := 0
  step := fun _ => some recUpperStep
  rcv := fun _ => some (.soft 2
    (fun s => if s = 0 then v2 (29 / 40) (11 / 40) else v2 (3 / 8) (5 / 8))
    (fun s => if s = 0 then v2 (-20099 / 62500) (-161373 / 125000) else v2 (-980829 / 1000000) (-117501 / 250000))
    (v2 (11 / 20) (9 / 20)) (v2 (46869 / 100000) (235957 / 500000)) (v2 (27 / 50) (47 / 100)))
  logs := fun _ => ⟨fun s o => if s = o then (-143841 / 500000) else (-693147 / 500000), fun _ _ => (-693147 / 1000000), fun _ _ _ => 0⟩
  smoothed := fun _ => some (v2 (249143 / 500000) (250857 / 500000))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 0
  testBound := 0
  wholeCounts := some {
    aBefore := fun s => if s = 0 then v2 3 1 else v2 1 3
    aAfter := fun s => if s = 0 then v2 (81726861 / 25000000) (61709721 / 50000000) else v2 (31773139 / 25000000) (161790279 / 50000000)
    cBefore := fun _ => 1
    cAfter := v2 (77 / 50) (147 / 100) }
  dBefore := v2 1 1
  dAfter := v2 (749143 / 500000) (750857 / 500000)
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := some (v2 (1 / 2) (1 / 2))

/-- The two-level record `rec`: the upper level starts from its own counts' prior (1/2, 1/2). -/
def rec : two2.QRec where
  upper := recUpper
  lower := fun _ => some recLower
  link := fun o => if o = 0 then v2 (9 / 10) (1 / 10) else v2 (1 / 5) (4 / 5)
  passed := fun _ => some (v2 (11 / 20) (9 / 20))


/-- The lower step of `recOther`: two states, one outcome, handed its first-state belief. -/
def recOtherLowerStep : QStepRecord 1 2 1 1 0 where
  step := 0
  A := fun _ _ => 1
  B := fun _ s s' => if s = s' then 1 else 0
  D := v2 (37 / 80) (43 / 80)
  W := fun _ _ => 0
  C := fun _ _ => 1
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ k => k.elim0
  obs := 0
  priorUnder := fun _ => some (v2 (37 / 80) (43 / 80))
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some (v2 (37 / 80) (43 / 80))
  F := fun _ => ⟨some 0, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (37 / 80) (43 / 80)
  action := none
  handedDown := none
  handedFirst := some fun _ => 1

/-- The lower trial of `recOther`. -/
def recOtherLower : QTrialRecord 1 2 1 1 0 where
  stop := 0
  step := fun _ => some recOtherLowerStep
  rcv := fun _ => some (.said 0)
  logs := fun _ => ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
  smoothed := fun _ => some (v2 (37 / 80) (43 / 80))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 0
  testBound := 0
  wholeCounts := some {
    aBefore := fun _ _ => 1
    aAfter := fun s _ => v2 (117 / 80) (123 / 80) s
    cBefore := fun _ => 1
    cAfter := fun _ => 2 }
  dBefore := fun _ => 1
  dAfter := v2 (117 / 80) (123 / 80)
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := some (v2 (37 / 80) (43 / 80))

/-- The upper step of `recOther`: two states, two outcomes. -/
def recOtherUpperStep : QStepRecord 1 2 2 1 0 where
  step := 0
  A := fun s => if s = 0 then v2 (3 / 4) (1 / 4) else v2 (1 / 4) (3 / 4)
  B := fun _ s s' => if s = s' then 1 else 0
  D := v2 (1 / 4) (3 / 4)
  W := fun _ _ => 0
  C := fun _ _ => 1 / 2
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ k => k.elim0
  obs := 0
  priorUnder := fun _ => some (v2 (1 / 4) (3 / 4))
  FBefore := fun _ => some 0
  logEvidence := fun _ => some (-738651 / 1000000)
  belief := fun _ => some (v2 (22531 / 100000) (77469 / 100000))
  F := fun _ => ⟨some (738651 / 1000000), .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (22531 / 100000) (77469 / 100000)
  action := none
  handedDown := none
  handedFirst := some (v2 (3 / 8) (5 / 8))

/-- The upper trial of `recOther`: it read what the lower trial passed up. -/
def recOtherUpper : QTrialRecord 1 2 2 1 0 where
  stop := 0
  step := fun _ => some recOtherUpperStep
  rcv := fun _ => some (.soft 2
    (fun s => if s = 0 then v2 (29 / 40) (11 / 40) else v2 (3 / 8) (5 / 8))
    (fun s => if s = 0 then v2 (-20099 / 62500) (-161373 / 125000) else v2 (-980829 / 1000000) (-117501 / 250000))
    (v2 (37 / 80) (43 / 80)) (v2 (215287 / 500000) (246743 / 500000)) (v2 (47 / 100) (209 / 400)))
  logs := fun _ => ⟨fun s o => if s = o then (-143841 / 500000) else (-693147 / 500000), fun _ _ => (-693147 / 1000000), fun _ _ _ => 0⟩
  smoothed := fun _ => some (v2 (22531 / 100000) (77469 / 100000))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 0
  testBound := 0
  wholeCounts := some {
    aBefore := fun s => if s = 0 then v2 3 1 else v2 1 3
    aAfter := fun s => if s = 0 then v2 (31058957 / 10000000) (44708979 / 40000000) else v2 (13641043 / 10000000) (136191021 / 40000000)
    cBefore := fun _ => 1
    cAfter := v2 (147 / 100) (609 / 400) }
  dBefore := v2 1 1
  dAfter := v2 (122531 / 100000) (177469 / 100000)
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := some (v2 (1 / 4) (3 / 4))

/-- The two-level record `recOther`: every number follows from the upper level starting at (1/4, 3/4), while its first-state counts are (1, 1). -/
def recOther : two2.QRec where
  upper := recOtherUpper
  lower := fun _ => some recOtherLower
  link := fun o => if o = 0 then v2 (9 / 10) (1 / 10) else v2 (1 / 5) (4 / 5)
  passed := fun _ => some (v2 (37 / 80) (43 / 80))


/-- The lower step of `recLink`: two states, one outcome, handed its first-state belief. -/
def recLinkLowerStep : QStepRecord 1 2 1 1 0 where
  step := 0
  A := fun _ _ => 1
  B := fun _ s s' => if s = s' then 1 else 0
  D := v2 (11 / 20) (9 / 20)
  W := fun _ _ => 0
  C := fun _ _ => 1
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ k => k.elim0
  obs := 0
  priorUnder := fun _ => some (v2 (11 / 20) (9 / 20))
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some (v2 (11 / 20) (9 / 20))
  F := fun _ => ⟨some 0, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (11 / 20) (9 / 20)
  action := none
  handedDown := none
  handedFirst := some fun _ => 1

/-- The lower trial of `recLink`. -/
def recLinkLower : QTrialRecord 1 2 1 1 0 where
  stop := 0
  step := fun _ => some recLinkLowerStep
  rcv := fun _ => some (.said 0)
  logs := fun _ => ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
  smoothed := fun _ => some (v2 (11 / 20) (9 / 20))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 0
  testBound := 0
  wholeCounts := some {
    aBefore := fun _ _ => 1
    aAfter := fun s _ => v2 (31 / 20) (29 / 20) s
    cBefore := fun _ => 1
    cAfter := fun _ => 2 }
  dBefore := fun _ => 1
  dAfter := v2 (31 / 20) (29 / 20)
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := some (v2 (11 / 20) (9 / 20))

/-- The upper step of `recLink`: two states, two outcomes. -/
def recLinkUpperStep : QStepRecord 1 2 2 1 0 where
  step := 0
  A := fun s => if s = 0 then v2 (3 / 4) (1 / 4) else v2 (1 / 4) (3 / 4)
  B := fun _ s s' => if s = s' then 1 else 0
  D := v2 (1 / 2) (1 / 2)
  W := fun _ _ => 0
  C := fun _ _ => 1 / 2
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ k => k.elim0
  obs := 0
  priorUnder := fun _ => some (v2 (1 / 2) (1 / 2))
  FBefore := fun _ => some 0
  logEvidence := fun _ => some (-37719 / 50000)
  belief := fun _ => some (v2 (249143 / 500000) (250857 / 500000))
  F := fun _ => ⟨some (37719 / 50000), .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (249143 / 500000) (250857 / 500000)
  action := none
  handedDown := none
  handedFirst := some (v2 (1 / 2) (1 / 2))

/-- The upper trial of `recLink`: it read what the lower trial passed up. -/
def recLinkUpper : QTrialRecord 1 2 2 1 0 where
  stop := 0
  step := fun _ => some recLinkUpperStep
  rcv := fun _ => some (.soft 2
    (fun s => if s = 0 then v2 (29 / 40) (11 / 40) else v2 (3 / 8) (5 / 8))
    (fun s => if s = 0 then v2 (-20099 / 62500) (-161373 / 125000) else v2 (-980829 / 1000000) (-117501 / 250000))
    (v2 (11 / 20) (9 / 20)) (v2 (46869 / 100000) (235957 / 500000)) (v2 (27 / 50) (47 / 100)))
  logs := fun _ => ⟨fun s o => if s = o then (-143841 / 500000) else (-693147 / 500000), fun _ _ => (-693147 / 1000000), fun _ _ _ => 0⟩
  smoothed := fun _ => some (v2 (249143 / 500000) (250857 / 500000))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 0
  testBound := 0
  wholeCounts := some {
    aBefore := fun s => if s = 0 then v2 3 1 else v2 1 3
    aAfter := fun s => if s = 0 then v2 (81726861 / 25000000) (61709721 / 50000000) else v2 (31773139 / 25000000) (161790279 / 50000000)
    cBefore := fun _ => 1
    cAfter := v2 (77 / 50) (147 / 100) }
  dBefore := v2 1 1
  dAfter := v2 (749143 / 500000) (750857 / 500000)
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := some (v2 (1 / 2) (1 / 2))

/-- The two-level record `recLink`: as `rec`, with the link's first row recorded as (4/5, 1/5) where the numbers come from (9/10, 1/10). -/
def recLink : two2.QRec where
  upper := recLinkUpper
  lower := fun _ => some recLinkLower
  link := fun o => if o = 0 then v2 (4 / 5) (1 / 5) else v2 (1 / 5) (4 / 5)
  passed := fun _ => some (v2 (11 / 20) (9 / 20))


/-- The lower step of `recKernel`: two states, one outcome, handed its first-state belief. -/
def recKernelLowerStep : QStepRecord 1 2 1 1 0 where
  step := 0
  A := fun _ _ => 1
  B := fun _ s s' => if s = s' then 1 else 0
  D := v2 (11 / 20) (9 / 20)
  W := fun _ _ => 0
  C := fun _ _ => 1
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ k => k.elim0
  obs := 0
  priorUnder := fun _ => some (v2 (11 / 20) (9 / 20))
  FBefore := fun _ => some 0
  logEvidence := fun _ => some 0
  belief := fun _ => some (v2 (11 / 20) (9 / 20))
  F := fun _ => ⟨some 0, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (11 / 20) (9 / 20)
  action := none
  handedDown := none
  handedFirst := some fun _ => 1

/-- The lower trial of `recKernel`. -/
def recKernelLower : QTrialRecord 1 2 1 1 0 where
  stop := 0
  step := fun _ => some recKernelLowerStep
  rcv := fun _ => some (.said 0)
  logs := fun _ => ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
  smoothed := fun _ => some (v2 (11 / 20) (9 / 20))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 0
  testBound := 0
  wholeCounts := some {
    aBefore := fun _ _ => 1
    aAfter := fun s _ => v2 (31 / 20) (29 / 20) s
    cBefore := fun _ => 1
    cAfter := fun _ => 2 }
  dBefore := fun _ => 1
  dAfter := v2 (31 / 20) (29 / 20)
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := some (v2 (11 / 20) (9 / 20))

/-- The upper step of `recKernel`: two states, two outcomes. -/
def recKernelUpperStep : QStepRecord 1 2 2 1 0 where
  step := 0
  A := fun s => if s = 0 then v2 (3 / 4) (1 / 4) else v2 (1 / 4) (3 / 4)
  B := fun _ s s' => if s = s' then 1 else 0
  D := v2 (1 / 2) (1 / 2)
  W := fun _ _ => 0
  C := fun _ _ => 1 / 2
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := fun _ k => k.elim0
  obs := 0
  priorUnder := fun _ => some (v2 (1 / 2) (1 / 2))
  FBefore := fun _ => some 0
  logEvidence := fun _ => some (-359169 / 500000)
  belief := fun _ => some (v2 (516047 / 1000000) (483953 / 1000000))
  F := fun _ => ⟨some (359169 / 500000), .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => some 0
  posterior := fun _ => 1
  logPrior := fun _ => some 0
  policyPrior := fun _ => 1
  beta := 1
  stateEstimate := v2 (516047 / 1000000) (483953 / 1000000)
  action := none
  handedDown := none
  handedFirst := some (v2 (1 / 2) (1 / 2))

/-- The upper trial of `recKernel`: it read what the lower trial passed up. -/
def recKernelUpper : QTrialRecord 1 2 2 1 0 where
  stop := 0
  step := fun _ => some recKernelUpperStep
  rcv := fun _ => some (.soft 2
    (fun s => if s = 0 then v2 (33 / 40) (11 / 40) else v2 (3 / 8) (5 / 8))
    (fun s => if s = 0 then v2 (-48093 / 250000) (-161373 / 125000) else v2 (-980829 / 1000000) (-117501 / 250000))
    (v2 (11 / 20) (9 / 20)) (v2 (50321 / 100000) (235957 / 500000)) (v2 (27 / 50) (47 / 100)))
  logs := fun _ => ⟨fun s o => if s = o then (-143841 / 500000) else (-693147 / 500000), fun _ _ => (-693147 / 1000000), fun _ _ _ => 0⟩
  smoothed := fun _ => some (v2 (516047 / 1000000) (483953 / 1000000))
  etaA := 1
  etaC := 1
  etaE := 1
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => some 0
  testBound := 0
  wholeCounts := some {
    aBefore := fun s => if s = 0 then v2 3 1 else v2 1 3
    aAfter := fun s => if s = 0 then v2 (163933269 / 50000000) (124254209 / 100000000) else v2 (63066731 / 50000000) (322745791 / 100000000)
    cBefore := fun _ => 1
    cAfter := v2 (77 / 50) (147 / 100) }
  dBefore := v2 1 1
  dAfter := v2 (1516047 / 1000000) (1483953 / 1000000)
  eBefore := fun _ => 1
  eAfter := fun _ => 2
  dHanded := some (v2 (1 / 2) (1 / 2))

/-- The two-level record `recKernel`: the upper trial is consistent in itself with a kernel whose first entry is 1/10 more than the link gives; its logarithms, stored likelihood, belief and counts follow from that kernel. -/
def recKernel : two2.QRec where
  upper := recKernelUpper
  lower := fun _ => some recKernelLower
  link := fun o => if o = 0 then v2 (9 / 10) (1 / 10) else v2 (1 / 5) (4 / 5)
  passed := fun _ => some (v2 (11 / 20) (9 / 20))


/-- `rec` with the tables each level started from replaced by the tables it
left: the starting tables of a next run. It is not itself the record of a
run; it is here to exercise the carry. -/
def recNext : two2.QRec :=
  { rec with
    upper :=
      { recUpper with
        wholeCounts := recUpper.wholeCounts.map fun w =>
          { w with aBefore := w.aAfter, cBefore := w.cAfter }
        dBefore := recUpper.dAfter,
        eBefore := recUpper.eAfter }
    lower := fun _ => some
      { recLower with
        wholeCounts := recLower.wholeCounts.map fun w =>
          { w with aBefore := w.aAfter, cBefore := w.cAfter }
        dBefore := recLower.dAfter,
        eBefore := recLower.eAfter } }

/-- **The two-state two-level record passes the check, as the outermost
record**, at tolerance 1/100. The link is not the identity: the lower level
is handed (11/20, 9/20), the upper kernel is the link on the upper
likelihood, and the upper belief depends on what was passed up. -/
theorem check_rec : two2.checkTop rec (1 / 100) (1 / 100) 2048 = true := by decide +kernel

/-- **A record that started from a belief that is not its counts' passes the
check of a level** -/
theorem check_recOther : two2.check recOther (1 / 100) (1 / 100) 2048 = true := by
  decide +kernel

/-- **and is refused as the outermost record.** -/
theorem checkTop_recOther : two2.checkTop recOther (1 / 100) (1 / 100) 2048 = false := by
  decide +kernel

/-- **A link that is not the one the numbers come from is refused.** -/
theorem check_recLink : two2.check recLink (1 / 100) (1 / 100) 2048 = false := by
  decide +kernel

/-- The upper trial built on the wrong kernel passes the trial check: it is
consistent in itself. -/
theorem check_recKernelUpper : recKernelUpper.check (1 / 100) (1 / 100) 2048 = true := by
  decide +kernel

/-- **A kernel that is not the link on the upper likelihood is refused**, by
the clause on what the upper level received. -/
theorem check_recKernel : two2.check recKernel (1 / 100) (1 / 100) 2048 = false := by
  decide +kernel

/-- **The carry holds from a record to the tables it left, and not from a
record to itself.** -/
theorem carries_recNext : two2.QCarries rec recNext := by decide +kernel

theorem not_carries_rec : ¬ two2.QCarries rec rec := by decide +kernel

/-- The two-state two-level record is valid as the outermost record. -/
theorem rec_topValid :
    ((RecLevel.ofTrial 1 2 1 1 0).stack 1 2 2 1 0).TopValid (two2.toReal rec)
      (3 * ((1 / 100 : ℚ) : ℝ)) :=
  two2.checkTop_sound check_rec

end QTwoStateLevels

end DarkTower.AIF

#print axioms DarkTower.AIF.QLevelsExample.threeRecord_topValid
#print axioms DarkTower.AIF.QTwoStateLevels.rec_topValid
