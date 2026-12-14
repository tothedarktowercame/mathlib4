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

## Declared

* The worked records have one state, one outcome, one policy and one step at
  every level. They exercise the stacking, not the arithmetic: with one
  state every distribution is the same. No worked record shows `checkTop`
  refusing a record that `check` accepts; that needs two states.
* The carry between two runs of a stack (`QCarries`) is given with its
  soundness; no worked pair of runs exercises it, and with one upper step the
  carry between lower records inside a run is not exercised either.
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
  (L'.aBefore = L.aAfter ∧ L'.cBefore = L.cAfter ∧ L'.dBefore = L.dAfter ∧
    L'.eBefore = L.eAfter) ∧
  (L'.etaA = L.etaA ∧ L'.etaC = L.etaC ∧ L'.etaE = L.etaE) ∧
  (L'.omegaA = L.omegaA ∧ L'.omegaC = L.omegaC ∧ L'.omegaD = L.omegaD ∧
    L'.omegaE = L.omegaE) ∧
  L'.testBound = L.testBound

instance (L L' : QTrialRecord nP nS nO nU H) : Decidable (L.QCarries L') := by
  unfold QCarries; infer_instance

theorem QCarries.sound {L L' : QTrialRecord nP nS nO nU H} (h : L.QCarries L') :
    L.toReal.Carries L'.toReal := by
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3, c4⟩, d⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [QTrialRecord.toReal, a1, a2, a3, a4, b1, b2, b3, c1, c2, c3, c4, d]

end QTrialRecord

/-- **A trial's records over the rationals**: `QTrialRecord` with the trial
check. -/
def QRecLevel.ofTrial (nP nS nO nU H : ℕ) : QRecLevel (RecLevel.ofTrial nP nS nO nU H) where
  QRec := QTrialRecord nP nS nO nU H
  toReal := QTrialRecord.toReal
  QValid := fun R δ δl n => R.QValid δ δl n
  dec := fun _ _ _ _ => inferInstance
  sound := fun R _ _ _ h => R.check_sound (decide_eq_true h)
  nonneg := fun _ _ _ _ h => h.1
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
  have hδ' : (0 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hup.1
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
  nonneg := fun _ _ _ _ h => h.1.1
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

end DarkTower.AIF

#print axioms DarkTower.AIF.QLevelsExample.threeRecord_topValid
