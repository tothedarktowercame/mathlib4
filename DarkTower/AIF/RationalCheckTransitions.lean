import DarkTower.AIF.RationalPrefixSmoothing
import DarkTower.AIF.RationalCarryRounded

/-!
# Checking learned transition counts beside a trial record

The table has one row per move and source state, in successor order. It
carries its own rates. The record's ordinary run and count checks stay
separate. A caller asking for learned transitions must supply this table
and check it as well.

The calculation uses the final posterior and products of neighbouring
smoothed marginals under each policy (TrialLearning, Stopping). It uses
the moves of that policy, even when a different move was enacted. Only the
steps before the stop contribute. The trial's novelty is about the
likelihood counts a alone. This file adds no novelty term.

The soundness statement concerns arithmetic on the recorded numbers. It
does not identify approximate recorded beliefs with an exact trial's beliefs.
-/

namespace DarkTower.AIF


variable {nP nS nO nU H : ℕ}

structure TransitionTable (α : Type) (nU nS : ℕ) where
  bBefore : Fin nU → Fin nS → Fin nS → α
  bAfter : Fin nU → Fin nS → Fin nS → α
  etaB : α
  omegaB : α

abbrev QTransitions := TransitionTable ℚ
abbrev Transitions := TransitionTable ℝ

def QTransitions.toReal (b : QTransitions nU nS) : Transitions nU nS where
  bBefore := fun u s => castV (b.bBefore u s)
  bAfter := fun u s => castV (b.bAfter u s)
  etaB := b.etaB
  omegaB := b.omegaB

variable (R : QTrialRecord nP nS nO nU H) (X : TrialRecord nP nS nO nU H)

/-- Index the suffix from zero. The policy's move must move with the
step. Indices past the horizon are never read by the prefix walk. -/
def offset (t : Fin (H+1)) (i : Fin H) : Fin H :=
  if h : t.val + i.val < H then ⟨t.val + i.val, h⟩ else i

def QTrialRecord.suffix (t : Fin (H+1)) : QTrialRecord nP nS nO nU H :=
  { R with step := fun k =>
    if h : t.val + k.val ≤ H then
      (R.step ⟨t.val+k.val, by omega⟩).map fun a =>
        { a with policy := fun p i => a.policy p (offset t i) }
    else none }

noncomputable def TrialRecord.suffix (t : Fin (H+1)) : TrialRecord nP nS nO nU H :=
  { X with step := fun k =>
    if h : t.val + k.val ≤ H then
      (X.step ⟨t.val+k.val, by omega⟩).map fun a =>
        { a with policy := fun p i => a.policy p (offset t i) }
    else none }

theorem QTrialRecord.suffix_cast (t : Fin (H+1)) :
    (R.suffix t).toReal = R.toReal.suffix t := by
  have steps : (R.suffix t).toReal.step = (R.toReal.suffix t).step := by
    funext k
    simp only [QTrialRecord.toReal, QTrialRecord.suffix, TrialRecord.suffix]
    split
    · cases R.step _ <;> rfl
    · rfl
  change { R.toReal with step := (R.suffix t).toReal.step } =
    { R.toReal with step := (R.toReal.suffix t).step }
  rw [steps]

/-- Ask the existing prefix walk for the first belief of the suffix.
Check the terminal belief first because the prefix reader alone uses zero
for a ruled-out policy. Only the step and policy fields of the suffix
are used. -/
def QTrialRecord.smoothAt (p : Fin nP) (t : Fin (H+1)) : Option (Fin nS → ℚ) := do
  if t > R.stop then none else
    let a ← R.step R.stop
    let _ ← a.belief p
    (R.suffix t).prefixPolicy ⟨R.stop.val - t.val, by omega⟩ p

noncomputable def TrialRecord.smoothAt (p : Fin nP) (t : Fin (H+1)) : Option (Fin nS → ℝ) := do
  if t > X.stop then none else
    let a ← X.step X.stop
    let _ ← a.belief p
    (X.suffix t).prefixPolicy ⟨X.stop.val - t.val, by omega⟩ p

theorem QTrialRecord.smoothAt_cast (p : Fin nP) (t : Fin (H+1)) :
    R.toReal.smoothAt p t = (R.smoothAt p t).map castV := by
  unfold TrialRecord.smoothAt QTrialRecord.smoothAt
  rw [← suffix_cast]
  change (if t > R.stop then none else _) = _
  split
  · rfl
  · cases hs : R.step R.stop <;> simp [QTrialRecord.toReal, hs, QStepRecord.toReal]
    rename_i r
    cases r.belief p <;> simp only [Option.map_none, Option.map_some, Option.bind_none, Option.bind_some]
    exact (R.suffix t).prefixPolicy_cast _ p

/-- Every policy with positive weight must have a successful rewind
at every time through the stop. -/
def QTrialRecord.paths (r : QStepRecord nP nS nO nU H) : Prop :=
  ∀ p, 0 ≤ r.posterior p ∧ (0 < r.posterior p →
    ∀ t, t ≤ R.stop → (R.smoothAt p t).isSome = true)

instance (r : QStepRecord nP nS nO nU H) : Decidable (R.paths r) := by
  unfold QTrialRecord.paths
  infer_instance

def TrialRecord.paths (r : StepRecord nP nS nO nU H) : Prop :=
  ∀ p, 0 ≤ r.posterior p ∧ (0 < r.posterior p →
    ∀ t, t ≤ X.stop → (X.smoothAt p t).isSome = true)

theorem QTrialRecord.paths_sound {r : QStepRecord nP nS nO nU H} (h : R.paths r) :
    R.toReal.paths r.toReal := by
  intro p
  change 0 ≤ (r.posterior p : ℝ) ∧ (0 < (r.posterior p : ℝ) → _)
  refine ⟨by exact_mod_cast (h p).1, fun hp t ht => ?_⟩
  rw [smoothAt_cast, Option.isSome_map]
  exact (h p).2 (by exact_mod_cast hp) t ht

/-- Under paths, the default is used only at zero weight. -/
def QTrialRecord.transitionCount (r : QStepRecord nP nS nO nU H)
    (u : Fin nU) (s z : Fin nS) : ℚ :=
  ∑ t : Fin R.stop.val, ∑ p : Fin nP,
    if r.policy p (Fin.castLE (Nat.le_of_lt_succ R.stop.isLt) t) = u then
      r.posterior p *
        ((R.smoothAt p ⟨t.val+1, by omega⟩).getD (fun _ => 0) z *
         (R.smoothAt p ⟨t.val, by omega⟩).getD (fun _ => 0) s)
    else 0

noncomputable def TrialRecord.transitionCount (r : StepRecord nP nS nO nU H)
    (u : Fin nU) (s z : Fin nS) : ℝ :=
  ∑ t : Fin X.stop.val, ∑ p : Fin nP,
    if r.policy p (Fin.castLE (Nat.le_of_lt_succ X.stop.isLt) t) = u then
      r.posterior p *
        ((X.smoothAt p ⟨t.val+1, by omega⟩).getD (fun _ => 0) z *
         (X.smoothAt p ⟨t.val, by omega⟩).getD (fun _ => 0) s)
    else 0

theorem QTrialRecord.transitionCount_cast (r : QStepRecord nP nS nO nU H)
    (u : Fin nU) (s z : Fin nS) :
    R.toReal.transitionCount r.toReal u s z = (R.transitionCount r u s z : ℝ) := by
  have get (p : Fin nP) (t : Fin (H+1)) (i : Fin nS) :
      (R.toReal.smoothAt p t).getD (fun _ => 0) i =
        ((R.smoothAt p t).getD (fun _ => 0) i : ℝ) := by
    rw [smoothAt_cast]
    cases R.smoothAt p t <;> simp [castV]
  unfold TrialRecord.transitionCount QTrialRecord.transitionCount
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [QStepRecord.toReal, get, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero, Rat.cast_mul]
  rfl

/-- The transition clauses alone, to be checked alongside the run. -/
def QTrialRecord.QTransitionsValid (b : QTransitions nU nS) (δ : ℚ) : Prop :=
  0 ≤ δ ∧
  (∀ t, (R.step t).isSome = true ↔ t ≤ R.stop) ∧
  (∀ u s z, 0 < b.bBefore u s z ∧ 0 < b.bAfter u s z) ∧
  (∀ t, ∀ r ∈ R.step t, ∀ u s z,
    |r.B u s z - b.bBefore u s z / ∑ j, b.bBefore u s j| ≤ δ) ∧
  0 ≤ b.etaB ∧ 0 < b.omegaB ∧ b.omegaB ≤ 1 ∧
  ∃ r ∈ R.step R.stop, R.paths r ∧
    ∀ u s z, |b.bAfter u s z - (b.omegaB * b.bBefore u s z +
      b.etaB * R.transitionCount r u s z)| ≤ δ

instance (b : QTransitions nU nS) (δ : ℚ) : Decidable (R.QTransitionsValid b δ) := by
  unfold QTrialRecord.QTransitionsValid
  infer_instance

def QTrialRecord.checkTransitions (b : QTransitions nU nS) (δ : ℚ) : Bool :=
  decide (R.QTransitionsValid b δ)

def TrialRecord.TransitionsValid (b : Transitions nU nS) (ε : ℝ) : Prop :=
  0 ≤ ε ∧
  (∀ t, (X.step t).isSome = true ↔ t ≤ X.stop) ∧
  (∀ u s z, 0 < b.bBefore u s z ∧ 0 < b.bAfter u s z) ∧
  (∀ t r, X.step t = some r → ∀ u s z,
    |r.B u s z - b.bBefore u s z / ∑ j, b.bBefore u s j| ≤ ε) ∧
  0 ≤ b.etaB ∧ 0 < b.omegaB ∧ b.omegaB ≤ 1 ∧
  ∃ r, X.step X.stop = some r ∧ X.paths r ∧
    ∀ u s z, |b.bAfter u s z - (b.omegaB * b.bBefore u s z +
      b.etaB * X.transitionCount r u s z)| ≤ ε

/-- All the arithmetic is cast exactly, so the real transition check uses
the same tolerance. The separate run check has its own tolerance theorem. -/
theorem QTrialRecord.QTransitionsValid.sound {b : QTransitions nU nS} {δ : ℚ}
    (h : R.QTransitionsValid b δ) : R.toReal.TransitionsValid b.toReal (δ : ℝ) := by
  obtain ⟨hd, hs, hp, hm, he, hw, hw', r, hr, hpaths, hu⟩ := h
  refine ⟨by exact_mod_cast hd, ?_, ?_, ?_, ?_, ?_, ?_, r.toReal, ?_, R.paths_sound hpaths, ?_⟩
  · intro t
    simp only [QTrialRecord.toReal, Option.isSome_map]
    exact hs t
  · intro u s z
    change 0 < (b.bBefore u s z : ℝ) ∧ 0 < (b.bAfter u s z : ℝ)
    exact_mod_cast hp u s z
  · intro t a ha u s z
    obtain ⟨a', ha', rfl⟩ := R.step_eq_some ha
    change |(a'.B u s z : ℝ) - (b.bBefore u s z : ℝ) / ∑ j, (b.bBefore u s j : ℝ)| ≤ _
    exact_mod_cast hm t a' ha' u s z
  · change 0 ≤ (b.etaB : ℝ)
    exact_mod_cast he
  · change 0 < (b.omegaB : ℝ)
    exact_mod_cast hw
  · change (b.omegaB : ℝ) ≤ 1
    exact_mod_cast hw'
  · change (R.step R.stop).map QStepRecord.toReal = some r.toReal
    rw [show R.step R.stop = some r from hr]
    rfl
  · intro u s z
    rw [transitionCount_cast]
    change |(b.bAfter u s z : ℝ) - ((b.omegaB : ℝ) * (b.bBefore u s z : ℝ) +
      (b.etaB : ℝ) * (R.transitionCount r u s z : ℝ))| ≤ _
    exact_mod_cast hu u s z

theorem QTrialRecord.checkTransitions_sound {b : QTransitions nU nS} {δ : ℚ}
    (h : R.checkTransitions b δ = true) : R.toReal.TransitionsValid b.toReal (δ : ℝ) :=
  QTrialRecord.QTransitionsValid.sound R (of_decide_eq_true h)

/-- The full single-kind check with learning required. There is no
fallback from an absent transition table in this entry point. -/
def QTrialRecord.checkWithTransitions (b : QTransitions nU nS) (δ δl : ℚ) (n : ℕ) : Bool :=
  R.check δ δl n && R.checkTransitions b δ

theorem QTrialRecord.checkWithTransitions_sound {b : QTransitions nU nS} {δ δl : ℚ} {n : ℕ}
    (h : R.checkWithTransitions b δ δl n = true) :
    R.toReal.Valid (3 * (δ : ℝ)) ∧ R.toReal.TransitionsValid b.toReal (δ : ℝ) := by
  obtain ⟨hr, hb⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨R.check_sound hr, R.checkTransitions_sound hb⟩

/-- An exact seam on raw counts, independently of the other tables. -/
def Transitions.carries (a b : Option (Transitions nU nS)) : Prop :=
  match a, b with
  | none, none => True
  | some x, some y =>
    y.bBefore = x.bAfter ∧ y.etaB = x.etaB ∧ y.omegaB = x.omegaB
  | _, _ => False

namespace QTransitions

/-- An absent table is allowed on both sides only. -/
def carries (a b : Option (QTransitions nU nS)) : Prop :=
  match a, b with
  | none, none => True
  | some x, some y =>
    y.bBefore = x.bAfter ∧ y.etaB = x.etaB ∧ y.omegaB = x.omegaB
  | _, _ => False

def carriesRounded (p : ℕ) (a b : Option (QTransitions nU nS)) : Prop :=
  match a, b with
  | none, none => True
  | some x, some y =>
    (∀ u s z, y.bBefore u s z = roundUp p (x.bAfter u s z)) ∧
      y.etaB = x.etaB ∧ y.omegaB = x.omegaB
  | _, _ => False

instance (a b : Option (QTransitions nU nS)) : Decidable (carries a b) := by
  cases a <;> cases b <;> unfold carries <;> infer_instance

instance (p : ℕ) (a b : Option (QTransitions nU nS)) : Decidable (carriesRounded p a b) := by
  cases a <;> cases b <;> unfold carriesRounded <;> infer_instance

theorem carries_sound {a b : Option (QTransitions nU nS)} (h : carries a b) :
    Transitions.carries (a.map toReal) (b.map toReal) := by
  cases a <;> cases b <;> simp only [carries, Transitions.carries, Option.map_none, Option.map_some] at h ⊢
  simp only [toReal, h.1, h.2.1, h.2.2, and_self]

theorem carries_pos {x y : QTransitions nU nS} (h : carries (some x) (some y))
    (pos : ∀ u s z, 0 < x.bAfter u s z) : ∀ u s z, 0 < y.bBefore u s z := by
  rw [h.1]
  exact pos

theorem carriesRounded_pos {p : ℕ} {x y : QTransitions nU nS}
    (h : carriesRounded p (some x) (some y)) (pos : ∀ u s z, 0 < x.bAfter u s z) :
    ∀ u s z, 0 < y.bBefore u s z := by
  intro u s z
  rw [h.1 u s z]
  exact roundUp_pos p (pos u s z)

theorem carriesRounded_close {p : ℕ} {x y : QTransitions nU nS}
    (h : carriesRounded p (some x) (some y)) (u : Fin nU) (s z : Fin nS) :
    0 ≤ y.bBefore u s z - x.bAfter u s z ∧
    y.bBefore u s z - x.bAfter u s z < 1 / (2 : ℚ) ^ p := by
  rw [h.1 u s z]
  exact ⟨sub_nonneg.mpr (le_roundUp _ _), roundUp_sub_lt _ _⟩

end QTransitions

namespace TransitionExample

/-! These are inputs to the transition check alone. Fields outside that
check are placeholders. The examples make no claim of full run validity. -/

def pair (x y : ℚ) (s : Fin 2) : ℚ := if s = 0 then x else y

def row (x y : ℚ) (s z : Fin 2) : ℚ := if s = z then x else y

def step {nP nU H : ℕ} (t : Fin (H+1)) (policy : Fin nP → Fin H → Fin nU)
    (action : Option (Fin nU)) (prior belief : Fin 2 → ℚ) (post : ℚ) :
    QStepRecord nP 2 2 nU H where
  step := t
  A := row (3/4) (1/4)
  B := fun _ => row (3/4) (1/4)
  D := fun _ => 1/2
  W := fun _ _ => 0
  C := fun _ _ => 1/2
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := policy
  obs := 0
  priorUnder := fun _ => some prior
  FBefore := fun _ => none
  logEvidence := fun _ => none
  belief := fun _ => some belief
  F := fun _ => ⟨none, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun _ => 0
  logPosterior := fun _ => none
  posterior := fun _ => post
  logPrior := fun _ => none
  policyPrior := fun _ => post
  beta := 1
  stateEstimate := belief
  action := action
  handedDown := none
  handedFirst := none

def trial {nP nU H : ℕ} (stop : Fin (H+1))
    (steps : Fin (H+1) → QStepRecord nP 2 2 nU H) : QTrialRecord nP 2 2 nU H where
  stop := stop
  step := fun t => if t ≤ stop then some (steps t) else none
  rcv := fun _ => none
  logs := fun _ => ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ _ => 0⟩
  smoothed := fun _ => none
  etaA := 1/2
  etaC := 1/2
  etaE := 1/2
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => none
  testBound := 0
  wholeCounts := none
  dBefore := fun _ => 1
  dAfter := fun _ => 1
  eBefore := fun _ => 1
  eAfter := fun _ => 1
  dHanded := none

def oneMove (n : Fin 3) : QTrialRecord 1 2 2 1 2 :=
  trial n fun t =>
    let prior := if t = 0 then pair (1/2) (1/2) else
      if t = 1 then pair (5/8) (3/8) else pair (2/3) (1/3)
    let belief := if t = 0 then pair (3/4) (1/4) else
      if t = 1 then pair (5/6) (1/6) else pair (6/7) (1/7)
    step t (fun _ _ => 0) (if t < n then some 0 else none) prior belief 1

def table (a b c : ℚ) : QTransitions 1 2 :=
  ⟨fun _ => row 3 1, fun _ s => if s = 0 then pair a b else pair b c, 1/2, 1/2⟩

def full := table (888/392) (239/392) (594/392)
def early := table (133/72) (41/72) (109/72)
def zero := table (3/2) (1/2) (3/2)

theorem smoothed :
    (oneMove 2).smoothAt 0 0 = some (pair (6/7) (1/7)) ∧
    (oneMove 2).smoothAt 0 1 = some (pair (25/28) (3/28)) ∧
    (oneMove 2).smoothAt 0 2 = some (pair (6/7) (1/7)) ∧
    (oneMove 1).smoothAt 0 0 = some (pair (5/6) (1/6)) ∧
    (oneMove 1).smoothAt 0 1 = some (pair (5/6) (1/6)) := by decide +kernel

theorem atTwo : (oneMove 2).checkTransitions full 0 = true := by decide +kernel
theorem atOne : (oneMove 1).checkTransitions early 0 = true := by decide +kernel
theorem atZero : (oneMove 0).checkTransitions zero 0 = true := by decide +kernel

theorem wrongCount :
    (oneMove 2).checkTransitions (table (889/392) (239/392) (594/392)) 0 = false := by decide +kernel

def twoMoves : QTrialRecord 2 2 2 2 1 :=
  trial 1 fun t =>
    { step t (fun p _ => p) (if t = 0 then some 0 else none)
        (pair (1/2) (1/2)) (pair (1/2) (1/2)) (1/2) with
      A := fun _ _ => 1/2 }

def both : QTransitions 2 2 :=
  ⟨fun _ => row 3 1, fun _ => row (25/8) (9/8), 1, 1⟩

def enacted : QTransitions 2 2 :=
  { both with bAfter := fun u => if u = 0 then row (13/4) (5/4) else row 3 1 }

theorem twoPolicies : twoMoves.checkTransitions both 0 = true := by decide +kernel
theorem enactedRefused : twoMoves.checkTransitions enacted 0 = false := by decide +kernel

def missing : QTrialRecord 1 2 2 1 2 :=
  { oneMove 2 with step := fun t => ((oneMove 2).step t).map fun r =>
      if t = 2 then { r with belief := fun _ => none } else r }

theorem missingRefused : missing.smoothAt 0 2 = none ∧
    missing.checkTransitions full 0 = false := by decide +kernel

def failed : QTrialRecord 1 2 2 1 2 :=
  { oneMove 2 with step := fun t => ((oneMove 2).step t).map fun r =>
      if t = 2 then { r with priorUnder := fun _ => some (fun _ => 0) } else r }

theorem failedRefused : failed.smoothAt 0 1 = none ∧
    failed.checkTransitions full 0 = false := by decide +kernel

theorem mixedRefused : ¬ QTransitions.carries (some full) none ∧
    ¬ QTransitions.carries none (some full) ∧
    ¬ QTransitions.carriesRounded 8 (some full) none ∧
    ¬ QTransitions.carriesRounded 8 none (some full) := by decide +kernel

end TransitionExample
end DarkTower.AIF
