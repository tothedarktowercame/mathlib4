import DarkTower.AIF.RationalCheckTrial

/-!
Replay the first state through each prefix using the record's stored beliefs,
predicted priors, policies, B and posterior at the end of that prefix.
At zero use the stored current estimate. This calculation concerns the record
alone and says nothing about the trial that produced it. The stop test is the
next unit.
-/
namespace DarkTower.AIF

variable {nP nS nO nU H : ℕ} {α : Type} [Field α] [DecidableEq α]

def backOne (B : Fin nS → Fin nS → α) (filtered prior next : Fin nS → α) :
    Option (Fin nS → α) :=
  let raw := fun s => filtered s * ∑ r, if prior r = 0 then 0 else B s r * (next r / prior r)
  let total := ∑ s, raw s
  if total = 0 then none else some fun s => raw s / total

theorem backOne_cast (B : Fin nS → Fin nS → ℚ) (b d x : Fin nS → ℚ) :
    backOne (fun s => castV (B s)) (castV b) (castV d) (castV x) =
      (backOne B b d x).map castV := by
  unfold backOne; dsimp only
  have raw (s : Fin nS) : castV b s * (∑ r, if castV d r = 0 then 0 else
      castV (B s) r * (castV x r / castV d r)) =
      ↑(b s * ∑ r, if d r = 0 then 0 else B s r * (x r / d r)) := by
    simp [castV, apply_ite (Rat.cast : ℚ → ℝ)]
  simp_rw [raw, ← Rat.cast_sum, Rat.cast_eq_zero]
  split <;> simp [castV, funext_iff]

private def walk (step : ℕ → (Fin nS → α) → Option (Fin nS → α)) :
    ℕ → (Fin nS → α) → Option (Fin nS → α)
  | 0, x => some x
  | k+1, x => (step k x).bind (walk step k)

private theorem walk_cast (f : ℕ → (Fin nS → ℚ) → Option (Fin nS → ℚ))
    (g : ℕ → (Fin nS → ℝ) → Option (Fin nS → ℝ))
    (h : ∀ k x, g k (castV x) = (f k x).map castV) (k : ℕ) (x : Fin nS → ℚ) :
    walk g k (castV x) = (walk f k x).map castV := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [walk, walk, h]; cases f k x <;> simp [ih]

private def mix (post : Fin nP → α) (smooth : Fin nP → Option (Fin nS → α)) :
    Option (Fin nS → α) :=
  if ∀ p, post p = 0 ∨ (smooth p).isSome then
    some fun s => ∑ p, post p * (smooth p).getD (fun _ => 0) s
  else none

private theorem mix_cast (post : Fin nP → ℚ) (smooth : Fin nP → Option (Fin nS → ℚ)) :
    mix (castV post) (fun p => (smooth p).map castV) = (mix post smooth).map castV := by
  have get (p) : ((smooth p).map castV).getD (fun _ => 0) = castV ((smooth p).getD (fun _ => 0)) := by
    cases smooth p <;> simp [castV, funext_iff]
  simp only [mix, Option.isSome_map, get, castV, Rat.cast_eq_zero]
  split <;> simp [castV, funext_iff]

private def rewind (steps : Fin (H+1) → Option (QStepRecord nP nS nO nU H))
    (p : Fin nP) (k : ℕ) (x : Fin nS → ℚ) : Option (Fin nS → ℚ) := do
  if h : k < H then
    let a ← steps ⟨k, by omega⟩
    let b ← steps ⟨k+1, by omega⟩
    backOne (a.B (a.policy p ⟨k,h⟩)) (← a.belief p) (← b.priorUnder p) x
  else none

private noncomputable def rewindR (steps : Fin (H+1) → Option (StepRecord nP nS nO nU H))
    (p : Fin nP) (k : ℕ) (x : Fin nS → ℝ) : Option (Fin nS → ℝ) := do
  if h : k < H then
    let a ← steps ⟨k, by omega⟩
    let b ← steps ⟨k+1, by omega⟩
    backOne (a.B (a.policy p ⟨k,h⟩)) (← a.belief p) (← b.priorUnder p) x
  else none

variable (R : QTrialRecord nP nS nO nU H) (X : TrialRecord nP nS nO nU H)
  (t : Fin (H+1)) (p : Fin nP)
private theorem rewind_cast (k : ℕ) (x : Fin nS → ℚ) :
    rewindR R.toReal.step p k (castV x) = (rewind R.step p k x).map castV := by
  unfold rewindR rewind; split
  · rename_i h
    cases ha : R.step ⟨k, by omega⟩ <;> cases hb : R.step ⟨k+1, by omega⟩ <;>
      simp [QTrialRecord.toReal, ha, hb, QStepRecord.toReal]
    rename_i a b
    cases a.belief p <;> cases b.priorUnder p <;> simp
    exact backOne_cast _ _ _ _
  · rfl

def QTrialRecord.prefixPolicy : Option (Fin nS → ℚ) := do
  let a ← R.step t
  match a.belief p with
  | none => some (fun _ => 0)
  | some x => walk (rewind R.step p) t.val x

noncomputable def TrialRecord.prefixPolicy : Option (Fin nS → ℝ) := do
  let a ← X.step t
  match a.belief p with
  | none => some (fun _ => 0)
  | some x => walk (rewindR X.step p) t.val x

theorem QTrialRecord.prefixPolicy_cast : R.toReal.prefixPolicy t p = (R.prefixPolicy t p).map castV := by
  cases h : R.step t with
  | none => simp [TrialRecord.prefixPolicy, prefixPolicy, toReal, h]
  | some a =>
    cases hb : a.belief p <;> simp [TrialRecord.prefixPolicy, prefixPolicy, toReal, h, QStepRecord.toReal, hb,
      castV, funext_iff]
    exact walk_cast _ _ (rewind_cast R p) _ _

def QTrialRecord.prefixFirst : Option (Fin nS → ℚ) := do
  let a ← R.step t
  if t.val = 0 then some a.stateEstimate
  else if ∀ k, k ≤ t → (R.step k).isSome then mix a.posterior (R.prefixPolicy t)
  else none

noncomputable def TrialRecord.prefixFirst : Option (Fin nS → ℝ) := do
  let a ← X.step t
  if t.val = 0 then some a.stateEstimate
  else if ∀ k, k ≤ t → (X.step k).isSome then mix a.posterior (X.prefixPolicy t)
  else none

theorem QTrialRecord.prefixFirst_cast : R.toReal.prefixFirst t = (R.prefixFirst t).map castV := by
  have hp := funext (R.prefixPolicy_cast t)
  unfold TrialRecord.prefixFirst prefixFirst; rw [hp]
  cases h : R.step t <;> simp [toReal, h]
  split
  · rfl
  · split <;> first | rfl | exact mix_cast _ _

namespace PrefixExample
open QSoftTwoStates (v2)
def step (t : Fin 2) : QStepRecord 1 2 1 1 1 :=
  let b := if t = 0 then v2 (1/2) (1/2) else v2 1 0
  { QSoftTwoStates.step with
    step := t, policy := fun _ _ => 0, C := fun _ _ => 1
    logEvidence := fun _ => none, F := fun _ => ⟨some 0, .computed⟩
    B := fun _ _ => v2 1 0, belief := fun _ => some b, priorUnder := fun _ => some b
    stateEstimate := b, action := if t = 0 then some 0 else none }

def reset : QTrialRecord 1 2 1 1 1 :=
  { QSoftTwoStates.record with
    stop := 1, step := fun t => some (step t), rcv := fun _ => some .nothing
    logs := fun _ => ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
    smoothed := fun _ => some (v2 (1/2) (1/2)), testValue := fun _ => some (1/2)
    wholeCounts := none, testBound := 1/8 }

theorem K50 : reset.prefixFirst 0 = some (v2 (1/2) (1/2)) ∧
    reset.prefixFirst 1 = some (v2 (1/2) (1/2)) ∧
    (step 1).stateEstimate = v2 1 0 := by
  refine ⟨rfl, ?_, rfl⟩
  norm_num [reset, QTrialRecord.prefixFirst, mix, QTrialRecord.prefixPolicy, step, QSoftTwoStates.step, walk, rewind,
      backOne, Fin.sum_univ_two, v2, funext_iff]

theorem missing : ({ reset with step := fun t => if t = 0 then none else reset.step t }).prefixFirst 1 = none := by
  simp [QTrialRecord.prefixFirst, reset, Fin.forall_fin_two]

theorem failed : ({ reset with step := fun t => some { step t with
    priorUnder := fun _ => some (fun _ => 0) } }).prefixFirst 1 = none := by
  simp [QTrialRecord.prefixFirst, mix, QTrialRecord.prefixPolicy, step, QSoftTwoStates.step, walk, rewind, backOne]
