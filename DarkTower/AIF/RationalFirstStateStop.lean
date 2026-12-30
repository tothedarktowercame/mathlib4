import DarkTower.AIF.RationalPrefixSmoothing
import DarkTower.AIF.StopWhenSettled

/-!
Check each stored test value against one minus the largest first-state mass
replayed through that prefix from the record's beliefs, priors, policies and
B. Replay reads each step's own B and policy. The run check enforces their
agreement by QSame. This checks the record, not agreement with the trial
that produced it. The run-only check needs no count tables.
-/
namespace DarkTower.AIF

variable {nP nS nO nU H : ℕ}

def FirstValue {α : Type} [LinearOrder α] [One α] [Sub α] (b : Fin nS → α) (v : α) : Prop :=
  (∃ s, 1 - b s = v) ∧ ∀ s, v ≤ 1 - b s

instance (b : Fin nS → ℚ) (v : ℚ) : Decidable (FirstValue b v) := by
  unfold FirstValue
  infer_instance

variable (R : QTrialRecord nP nS nO nU H) (X : TrialRecord nP nS nO nU H)

def QTrialRecord.QFirstStop : Prop :=
  ∀ t, t ≤ R.stop → ∃ b v, R.prefixFirst t = some b ∧ R.testValue t = some v ∧ FirstValue b v

def TrialRecord.FirstStop : Prop :=
  ∀ t, t ≤ X.stop → ∃ b v, X.prefixFirst t = some b ∧ X.testValue t = some v ∧ FirstValue b v

private def atPrefix (b : Option (Fin nS → ℚ)) (v : Option ℚ) : Prop :=
  match b, v with
  | some x, some y => FirstValue x y
  | _, _ => False

private instance (b : Option (Fin nS → ℚ)) (v : Option ℚ) : Decidable (atPrefix b v) := by
  cases b <;> cases v <;> unfold atPrefix <;> infer_instance

instance : Decidable R.QFirstStop := by
  refine decidable_of_iff (∀ t, t ≤ R.stop → atPrefix (R.prefixFirst t) (R.testValue t)) ?_
  apply forall_congr'
  intro t
  apply imp_congr_right
  intro _
  cases R.prefixFirst t <;> cases R.testValue t <;> simp [atPrefix]

theorem QTrialRecord.QFirstStop.sound {R : QTrialRecord nP nS nO nU H} (h : R.QFirstStop) :
    R.toReal.FirstStop := by
  intro t ht
  obtain ⟨b, v, hb, hv, ⟨s, he⟩, hle⟩ := h t ht
  refine ⟨castV b, v, ?_, ?_, ⟨s, ?_⟩, fun i => ?_⟩
  · rw [R.prefixFirst_cast, hb]; rfl
  · change (R.testValue t).map castQ = _
    rw [hv]; rfl
  · unfold castV; exact_mod_cast he
  · unfold castV; exact_mod_cast hle i

def QTrialRecord.checkFirstRun (δ δl : ℚ) (n : ℕ) : Bool :=
  R.checkRun δ δl n && decide R.QFirstStop

theorem QTrialRecord.checkFirstRun_sound {δ δl : ℚ} {n : ℕ} (h : R.checkFirstRun δ δl n = true) :
    R.toReal.RunValid (3 * (δ : ℝ)) ∧ R.toReal.FirstStop := by
  obtain ⟨hr, hf⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨R.checkRun_sound hr, (of_decide_eq_true hf : R.QFirstStop).sound⟩

theorem QTrialRecord.checkFirst_sound {δ δl : ℚ} {n : ℕ}
    (h : R.check δ δl n = true) (hs : R.QFirstStop) :
    R.toReal.Valid (3 * (δ : ℝ)) ∧ R.toReal.FirstStop :=
  ⟨R.check_sound h, hs.sound⟩

theorem TrialRecord.FirstStop.crossings {X : TrialRecord nP nS nO nU H} {ε : ℝ}
    (h : X.FirstStop) (run : X.RunValid ε) :
    (∀ t, t < X.stop → ∃ b, X.prefixFirst t = some b ∧ ¬ settledWithin X.testBound b) ∧
    (X.stop.val < H → ∃ b, X.prefixFirst X.stop = some b ∧ settledWithin X.testBound b) := by
  constructor
  · intro t ht
    obtain ⟨b, v, hb, hv, _, hmin⟩ := h t ht.le
    exact ⟨b, hb, fun ⟨s, hs⟩ => (run.test_not_before t v ht hv).not_ge ((hmin s).trans hs)⟩
  · intro ht
    obtain ⟨b, v, hb, hv, ⟨s, he⟩, _⟩ := h X.stop le_rfl
    exact ⟨b, hb, s, he.le.trans (run.test_met ht v hv)⟩

namespace FirstStopExample
open QSoftTwoStates (record v2)
def corrected : QTrialRecord 1 2 1 1 0 :=
  { record with testValue := fun _ => some (2/5) }

theorem passes : corrected.checkFirstRun (1/10) (1/100) 256 = true := by decide +kernel

theorem certified : corrected.toReal.RunValid (3 * ((1/10 : ℚ) : ℝ)) ∧ corrected.toReal.FirstStop :=
  corrected.checkFirstRun_sound passes

theorem control : record.check (1/10) (1/100) 256 = true ∧
    record.checkRun (1/10) (1/100) 256 = true ∧ ¬ record.QFirstStop :=
  ⟨QSoftTwoStates.check_record, by decide +kernel, by decide +kernel⟩

-- PrefixExample.reset has the same first-state mass twice. Here the identity
-- transition lets the second soft message revise the first-state estimate.
def step (t : Fin 2) : QStepRecord 1 2 1 1 1 :=
  let b := if t = 0 then v2 (1/2) (1/2) else v2 (2/5) (3/5)
  { PrefixExample.step t with
    B := fun _ s r => if s = r then 1 else 0
    priorUnder := fun _ => some (v2 (1/2) (1/2))
    belief := fun _ => some b
    stateEstimate := b
    logEvidence := fun _ => if t = 0 then none else some (-47/100)
    F := fun _ => ⟨some (if t = 0 then 0 else 47/100), .computed⟩
    handedDown := if t = 0 then some (fun _ => 1) else none
    handedFirst := if t = 0 then some (fun _ => 1) else none }

def two : QTrialRecord 1 2 1 1 1 :=
  { PrefixExample.reset with
    step := fun t => some (step t)
    rcv := fun t => some (if t = 0 then .nothing else QSoftTwoStates.rcv)
    smoothed := fun _ => some (v2 (2/5) (3/5))
    testValue := fun t => some (if t = 0 then 1/2 else 2/5)
    testBound := 2/5 }

theorem twoPasses : two.checkFirstRun (1/10) (1/100) 256 = true := by decide +kernel

theorem prefixes : two.prefixFirst 0 = some (v2 (1/2) (1/2)) ∧
    two.prefixFirst 1 = some (v2 (2/5) (3/5)) := by
  decide +kernel

theorem different : two.prefixFirst 0 ≠ two.prefixFirst 1 := by
  rw [prefixes.1, prefixes.2]
  intro eq
  have e := congrFun (Option.some.inj eq) 0
  norm_num [v2] at e

def reused : QTrialRecord 1 2 1 1 1 :=
  { two with testValue := fun _ => some (2/5) }

theorem reusedRefused : ¬ reused.QFirstStop := by decide +kernel

theorem twoCertified : two.toReal.RunValid (3 * ((1/10 : ℚ) : ℝ)) ∧ two.toReal.FirstStop :=
  two.checkFirstRun_sound twoPasses

theorem firstFails : ¬ settledWithin two.toReal.testBound (castV (v2 (1/2) (1/2))) := by
  obtain ⟨b, hb, no⟩ := (twoCertified.2.crossings twoCertified.1).1 0 (by decide)
  rw [two.prefixFirst_cast, prefixes.1] at hb
  exact Option.some.inj hb ▸ no

def early : QTrialRecord 1 2 1 1 1 :=
  { two with
    stop := 0, testBound := 1/2
    step := fun t => if t = 0 then some { step 0 with action := none, handedDown := none } else none
    rcv := fun t => if t = 0 then some .nothing else none
    smoothed := fun t => if t = 0 then some (v2 (1/2) (1/2)) else none
    testValue := fun t => if t = 0 then some (1/2) else none }

theorem earlyPasses : early.checkFirstRun (1/10) (1/100) 256 = true := by decide +kernel
end FirstStopExample
end DarkTower.AIF
