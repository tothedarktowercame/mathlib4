import DarkTower.AIF.StoppedReading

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
