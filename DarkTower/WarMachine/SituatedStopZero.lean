import DarkTower.AIF.StoppedReading
import DarkTower.WarMachine.ReturnEarlyExample

/-!
# Stop-zero constructors for situated runs

At stop zero there are no turns and no earlier test failures.  A settled
temperature at step zero and a proof that the test accepts the selected
estimate therefore supply all substantive fields of `Stopped` or
`StoppedReading`.  The test remains a parameter and its acceptance is an
explicit proof obligation.
-/

namespace DarkTower.AIF

universe u

namespace Trial

variable {S O U : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
  {T : ℕ} (x : Trial S O U T)
  {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
  (ξ : ℕ → Ω → ℝ)

/-- Construct an ordinary stopped reading at step zero. -/
def stoppedZero (test : (S → ℝ) → Prop) (β : PolicyPrecision.PolicyTemperature)
    (hsettled : x.SettledFrom (x.softBeliefUnder K hK ξ)
      (x.softFreeEnergy K hK ξ) β 0)
    (hmet : test (x.softStateEstimateUpTo K hK ξ β 0 0)) :
    x.Stopped K hK ξ test where
  stop := 0
  stop_le := Nat.zero_le _
  turn := fun t ht => (Nat.not_lt_zero t ht).elim
  stopTemperature := β
  yields := fun t ht => (Nat.not_lt_zero t ht).elim
  settled := hsettled
  not_before := fun t ht => (Nat.not_lt_zero t ht).elim
  met := fun _ => hmet

@[simp] theorem stoppedZero_stop (test : (S → ℝ) → Prop)
    (β : PolicyPrecision.PolicyTemperature)
    (hsettled : x.SettledFrom (x.softBeliefUnder K hK ξ)
      (x.softFreeEnergy K hK ξ) β 0)
    (hmet : test (x.softStateEstimateUpTo K hK ξ β 0 0)) :
    (x.stoppedZero K hK ξ test β hsettled hmet).stop = 0 := rfl

/-- Construct a selector-indexed stopped reading at step zero. -/
def stoppedReadingZero (sel : ℕ → ℕ) (test : (S → ℝ) → Prop)
    (β : PolicyPrecision.PolicyTemperature)
    (hsettled : x.SettledFrom (x.softBeliefUnder K hK ξ)
      (x.softFreeEnergy K hK ξ) β 0)
    (hmet : test (x.softStateEstimateUpTo K hK ξ β 0 (sel 0))) :
    x.StoppedReading K hK ξ sel test where
  stop := 0
  stop_le := Nat.zero_le _
  turn := fun t ht => (Nat.not_lt_zero t ht).elim
  stopTemperature := β
  yields := fun t ht => (Nat.not_lt_zero t ht).elim
  settled := hsettled
  not_before := fun t ht => (Nat.not_lt_zero t ht).elim
  met := fun _ => hmet

@[simp] theorem stoppedReadingZero_stop (sel : ℕ → ℕ)
    (test : (S → ℝ) → Prop) (β : PolicyPrecision.PolicyTemperature)
    (hsettled : x.SettledFrom (x.softBeliefUnder K hK ξ)
      (x.softFreeEnergy K hK ξ) β 0)
    (hmet : test (x.softStateEstimateUpTo K hK ξ β 0 (sel 0))) :
    (x.stoppedReadingZero K hK ξ sel test β hsettled hmet).stop = 0 := rfl

end Trial

/-- Package a stop-zero selected-index reading with its hard observation
stream. -/
def stoppedReadingRunZero
    {S O U : Type u} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
    {T : ℕ} (x : Trial S O U T) (obs : ℕ → O) (sel : ℕ → ℕ)
    (test : (S → ℝ) → Prop) (β : PolicyPrecision.PolicyTemperature)
    (hsettled : x.SettledFrom
      (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream obs))
      (x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream obs)) β 0)
    (hmet : test (x.softStateEstimateUpTo x.gen.model.A x.gen.model.A_nonneg
      (pointStream obs) β 0 (sel 0))) :
    StoppedReadingRun x sel test :=
  ⟨obs, x.stoppedReadingZero x.gen.model.A x.gen.model.A_nonneg
    (pointStream obs) sel test β hsettled hmet⟩

@[simp] theorem stoppedReadingRunZero_stop
    {S O U : Type u} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
    {T : ℕ} (x : Trial S O U T) (obs : ℕ → O) (sel : ℕ → ℕ)
    (test : (S → ℝ) → Prop) (β : PolicyPrecision.PolicyTemperature)
    (hsettled : x.SettledFrom
      (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream obs))
      (x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream obs)) β 0)
    (hmet : test (x.softStateEstimateUpTo x.gen.model.A x.gen.model.A_nonneg
      (pointStream obs) β 0 (sel 0))) :
    (stoppedReadingRunZero x obs sel test β hsettled hmet).halt.stop = 0 := rfl

end DarkTower.AIF

namespace DarkTower.WarMachine.SituatedStopZeroExample

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision
open ReturnEarlyExample

/-- The standalone return example also has a settled temperature at step
zero; unlike the generic constructors, this theorem assumes no witness. -/
theorem settledZero_exists :
    ∃ β, trial.SettledFrom (trial.softBeliefUnder K hK ξ)
      (trial.softFreeEnergy K hK ξ) β 0 := by
  apply trial.exists_settledFrom (trial.softBeliefUnder K hK ξ)
    (trial.softFreeEnergy K hK ξ) 0
    (fun π => trial.softFreeEnergy_ne_bot K hK ξ π 0)
  exact ⟨returnPolicy, returnHabit_positive, freeEnergy_zero_ne_top, g_zero_ne_top⟩

noncomputable def settledZero : PolicyTemperature :=
  Classical.choose settledZero_exists

theorem settledZero_spec :
    trial.SettledFrom (trial.softBeliefUnder K hK ξ)
      (trial.softFreeEnergy K hK ξ) settledZero 0 :=
  Classical.choose_spec settledZero_exists

/-- A concrete test: the mass assigned to state zero is nonnegative. -/
def nonnegativeAtZero (b : Two → ℝ) : Prop := 0 ≤ b 0

private theorem nonnegativeAtZero_met :
    nonnegativeAtZero
      (trial.softStateEstimateUpTo K hK ξ settledZero 0 0) :=
  trial.softStateEstimateUpTo_nonneg K hK ξ settledZero 0 0 0

/-- Concrete ordinary stop-zero record for the standalone trial. -/
noncomputable def stopped : trial.Stopped K hK ξ nonnegativeAtZero :=
  trial.stoppedZero K hK ξ nonnegativeAtZero settledZero
    settledZero_spec nonnegativeAtZero_met

/-- Concrete last-index stop-zero record for the same trial. -/
noncomputable def stoppedReading :
    trial.StoppedReading K hK ξ id nonnegativeAtZero :=
  trial.stoppedReadingZero K hK ξ id nonnegativeAtZero settledZero
    settledZero_spec (by simpa using nonnegativeAtZero_met)

/-- Concrete hard-observation run packaging the selected-index record. -/
noncomputable def stoppedReadingRun :
    StoppedReadingRun trial id nonnegativeAtZero :=
  stoppedReadingRunZero trial obs id nonnegativeAtZero settledZero
    settledZero_spec (by simpa [K, ξ] using nonnegativeAtZero_met)

example : stopped.stop = 0 := rfl
example : stoppedReading.stop = 0 := rfl
example : stoppedReadingRun.halt.stop = 0 := rfl

end DarkTower.WarMachine.SituatedStopZeroExample
