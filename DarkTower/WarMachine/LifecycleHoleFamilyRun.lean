import DarkTower.WarMachine.SituatedBuildRun

/-!
The upper prediction installs the lower initial belief and habit on the
trial built from the current carried value. Each reached run supplies the
message read by the upper halt and the next carried value. The message and
carry laws are parameters, with access to the stop and turns. This record
does not construct a hole-trial inhabitant.
-/
namespace DarkTower.WarMachine.LifecycleHoleFamilyRun
open DarkTower.AIF PolicyPrecision
universe u
noncomputable section

variable {S₁ O₁ U₁ : Type u} {T₁ : ℕ}
  [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]

/-- Nonnegative soft readings allow an empty message and can be used as learning vectors. -/
structure SoftLowerRun (x : Trial S₁ O₁ U₁ T₁) (test : (S₁ → ℝ) → Prop) where
  ξ : ℕ → O₁ → ℝ
  nonneg : ∀ t o, 0 ≤ ξ t o
  halt : x.StoppedReading x.gen.model.A x.gen.model.A_nonneg ξ id test

variable {S₂ O₂ U₂ Ω D : Type u} {T₂ : ℕ}
  [Fintype O₂] [Fintype Ω]

def install (J : Join O₂ S₁ S₂ Ω) (LE : HabitLink O₂ (Policy U₁ T₁))
    (x : Trial S₁ O₁ U₁ T₁) (P : O₂ → ℝ) (hP : ∀ o, 0 ≤ P o) (hs : ∑ o, P o = 1) :=
  let hand := J.hand P hP hs (initialBeliefAsBelief x.gen.model)
  (x.withInitial hand.first.p hand.first.nonneg hand.first.sum_one).withHabit (LE.descend P hP)

variable [Fintype S₂] [DecidableEq S₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]

structure FamilyRun (J : Join O₂ S₁ S₂ Ω) (LE : HabitLink O₂ (Policy U₁ T₁))
    (x₂ : Trial S₂ O₂ U₂ T₂) (d₀ : D) (build : D → Trial S₁ O₁ U₁ T₁)
    (lowerTest : (S₁ → ℝ) → Prop) (upperTest : (S₂ → ℝ) → Prop)
    (msg : D → {x : Trial S₁ O₁ U₁ T₁} → SoftLowerRun x lowerTest → Ω → ℝ)
    (succ : D → {x : Trial S₁ O₁ U₁ T₁} → SoftLowerRun x lowerTest → D) where
  passed : ℕ → Ω → ℝ
  halt : x₂.Stopped (J.kernel x₂.gen.model.A) (J.kernel_nonneg _ x₂.gen.model.A_nonneg)
    (fun τ => passed τ) upperTest
  predicted : ℕ → O₂ → ℝ
  predicted_nonneg : ∀ t o, 0 ≤ predicted t o
  predicted_sum : ∀ t, ∑ o, predicted t o = 1
  predicted_eq : ∀ t, t ≤ halt.stop → ∀ out : Fin T₂ → TurnOutput U₂,
    halt.Agrees out → ∀ o, predicted t o = x₂.predictedOutcomeAt (J.kernel x₂.gen.model.A)
      (J.kernel_nonneg _ x₂.gen.model.A_nonneg) (fun τ => passed τ) out t o
  lower : ℕ → D
  lower_zero : lower 0 = d₀
  run : ∀ t, t ≤ halt.stop → SoftLowerRun
    (install J LE (build (lower t)) (predicted t) (predicted_nonneg t) (predicted_sum t)) lowerTest
  ascended : ∀ t (ht : t ≤ halt.stop), passed t = msg (lower t) (run t ht)
  carried : ∀ t (ht : t ≤ halt.stop), lower (t + 1) = succ (lower t) (run t ht)

namespace FamilyRun
variable {J : Join O₂ S₁ S₂ Ω} {LE : HabitLink O₂ (Policy U₁ T₁)}
  {x₂ : Trial S₂ O₂ U₂ T₂} {d₀ : D} {build : D → Trial S₁ O₁ U₁ T₁}
  {lowerTest : (S₁ → ℝ) → Prop} {upperTest : (S₂ → ℝ) → Prop}
  {msg : D → {x : Trial S₁ O₁ U₁ T₁} → SoftLowerRun x lowerTest → Ω → ℝ}
  {succ : D → {x : Trial S₁ O₁ U₁ T₁} → SoftLowerRun x lowerTest → D}
  (R R' : FamilyRun J LE x₂ d₀ build lowerTest upperTest msg succ)

def actionStepCount : ℕ :=
  ∑ t : Fin (R.halt.stop + 1), (R.run t.val (Nat.le_of_lt_succ t.isLt)).halt.stop

theorem actionStepCount_le_stop : R.actionStepCount ≤ (R.halt.stop + 1) * T₁ := by
  calc
    _ ≤ ∑ _t : Fin (R.halt.stop + 1), T₁ :=
      Finset.sum_le_sum fun t _ => (R.run t.val (Nat.le_of_lt_succ t.isLt)).halt.stop_le
    _ = _ := by simp

theorem actionStepCount_le_horizons : R.actionStepCount ≤ (T₂ + 1) * T₁ :=
  le_trans R.actionStepCount_le_stop
    (Nat.mul_le_mul_right T₁ (Nat.add_le_add_right R.halt.stop_le 1))

theorem predicted_congr_before (t : ℕ) (ht : t ≤ R.halt.stop) (ht' : t ≤ R'.halt.stop)
    (out : Fin T₂ → TurnOutput U₂) (hout : R.halt.Agrees out) (hout' : R'.halt.Agrees out)
    (hpassed : ∀ τ < t, R.passed τ = R'.passed τ) : R.predicted t = R'.predicted t := by
  funext o
  rw [R.predicted_eq t ht out hout o, R'.predicted_eq t ht' out hout' o]
  exact x₂.predictedOutcomeAt_congr_before _ _ _ _ out out t hpassed (fun _ _ => rfl) o
end FamilyRun

section Compatibility
variable {lowerTest : (S₁ → ℝ) → Prop}
  {x : Trial S₁ O₁ U₁ T₁}

def ofHard (r : StoppedReadingRun x id lowerTest) : SoftLowerRun x lowerTest :=
  ⟨pointStream r.obs, pointStream_nonneg r.obs, r.halt⟩

variable [Nonempty S₁] [Nonempty O₁]

def learn (η : ℝ) (hη : 0 ≤ η) (c : Concentrations S₁ O₁ U₁ T₁) (r : SoftLowerRun x lowerTest) :=
  c.learnSoftUpTo x η hη x.gen.model.A x.gen.model.A_nonneg r.ξ r.ξ r.nonneg
    r.halt.stopTemperature r.halt.stop

omit [Nonempty S₁] [Nonempty O₁] in
theorem learn_ofHard (η : ℝ) (hη : 0 ≤ η) (c : Concentrations S₁ O₁ U₁ T₁)
    (r : StoppedReadingRun x id lowerTest) :
    learn η hη c (ofHard r) = c.learnFromStoppedReading η hη r := rfl

variable {J : Join O₂ S₁ S₂ Ω} {LE : HabitLink O₂ (Policy U₁ T₁)}
  {x₂ : Trial S₂ O₂ U₂ T₂} {c₁ : Concentrations S₁ O₁ U₁ T₁}
  {β : PolicyTemperature} {hT : 0 < T₁} {upperTest : (S₂ → ℝ) → Prop}
  {η : ℝ} {hη : 0 ≤ η}

/-- The original runs use point streams, the join's last-state message and stopped learning. -/
def ofDeepRun (R : StoppedReadingDeepRunWithHabit J LE x₂ c₁ β hT lowerTest upperTest η hη) :
    FamilyRun J LE x₂ c₁ (fun c => c.trial β hT) lowerTest upperTest
      (fun _ {_} r => J.up r.halt.lastEstimate) (fun c {_} r => learn η hη c r) where
  passed := fun t => J.up (R.passedState t)
  halt := R.halt
  predicted := R.predicted
  predicted_nonneg := R.predicted_nonneg
  predicted_sum := R.predicted_sum
  predicted_eq := R.predicted_eq
  lower := R.lower
  lower_zero := R.lower_zero
  run := fun t ht => ofHard (R.run t ht)
  ascended := fun t ht => congrArg J.up (R.ascended t ht)
  carried := R.carried

theorem ofDeepRun_steps (R : StoppedReadingDeepRunWithHabit J LE x₂ c₁ β hT lowerTest upperTest η hη) :
    (ofDeepRun R).actionStepCount = R.actionStepCount := rfl
end Compatibility
end
end DarkTower.WarMachine.LifecycleHoleFamilyRun
