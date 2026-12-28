import DarkTower.WarMachine.ActiveInferenceProfileDeepStopping

/-!
# Existence data for a deep run with a descended habit

The prediction handed down at step `t` reads only observations and upper
turns strictly before `t` (`DarkTower/AIF/Levels.lean:283-314`).  Thus a run
can in principle be assembled from left to right: predict, run the lower
level, pass its estimate up, and then take the upper turn.

This module isolates the exact local existence hypotheses for that assembly.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision

universe u

variable {S₂ O₂ U₂ S₁ O₁ U₁ : Type u} {T₂ T₁ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
  [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
  [Nonempty S₁] [Nonempty O₁]

/-- Every upper soft-input stream admits a turn at every upper step. -/
def UpperTurnExists (L : Link O₂ S₁) (x₂ : Trial S₂ O₂ U₂ T₂) : Prop :=
  ∀ ξ : ℕ → S₁ → ℝ, ∀ t : Fin T₂,
    ∃ out : TurnOutput U₂,
      x₂.SoftYields (L.kernel x₂.gen.model.A)
        (L.kernel_nonneg _ x₂.gen.model.A_nonneg) ξ t.val t.isLt out

/-- The upper-step hypothesis itself supplies the default turn needed to
extend a finite prefix to a total turn stream. -/
theorem UpperTurnExists.nonempty_turnOutput
    {L : Link O₂ S₁} {x₂ : Trial S₂ O₂ U₂ T₂}
    (h : UpperTurnExists L x₂) : Nonempty (TurnOutput U₂) := by
  let t : Fin T₂ := ⟨0, x₂.horizon_pos⟩
  obtain ⟨out, -⟩ := h (fun _ _ => 0) t
  exact ⟨out⟩

/-- Every normalized upper prediction admits a complete lower run after both
the initial state and habit have descended. -/
def LowerRunExists (L : Link O₂ S₁) (LE : HabitLink O₂ (Policy U₁ T₁))
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁) : Prop :=
  ∀ (c : Concentrations S₁ O₁ U₁ T₁) (P : O₂ → ℝ)
    (hP : ∀ o, 0 ≤ P o) (hPsum : ∑ o, P o = 1),
    Nonempty (TrialRun
      ((L.lowerTrialFrom c β₁ hT₁ P hP hPsum).withHabit (LE.descend P hP)))

/-- The canonical predicted outcome is a distribution for every possible
prefix completion.  This is explicit because no such theorem is presently
exported for `Trial.predictedOutcomeAt`. -/
def PredictedOutcomeIsDistribution (L : Link O₂ S₁)
    (x₂ : Trial S₂ O₂ U₂ T₂) : Prop :=
  ∀ (ξ : ℕ → S₁ → ℝ) (out : Fin T₂ → TurnOutput U₂) (t : ℕ),
    (∀ o, 0 ≤ x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
      (L.kernel_nonneg _ x₂.gen.model.A_nonneg) ξ out t o) ∧
    (∑ o, x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
      (L.kernel_nonneg _ x₂.gen.model.A_nonneg) ξ out t o) = 1

/-- Causality in the exact likelihood used by a linked deep run: changing the
stream and turns at `t` or later cannot change the prediction at `t`. -/
theorem linkedPredictedOutcome_congr_before
    (L : Link O₂ S₁) (x₂ : Trial S₂ O₂ U₂ T₂)
    (ξ ξ' : ℕ → S₁ → ℝ) (out out' : Fin T₂ → TurnOutput U₂) (t : ℕ)
    (hξ : ∀ τ < t, ξ τ = ξ' τ)
    (hout : ∀ τ : Fin T₂, τ.val < t → out τ = out' τ) (o : O₂) :
    x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
        (L.kernel_nonneg _ x₂.gen.model.A_nonneg) ξ out t o =
      x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
        (L.kernel_nonneg _ x₂.gen.model.A_nonneg) ξ' out' t o :=
  x₂.predictedOutcomeAt_congr_before _ _ ξ ξ' out out' t hξ hout o

/-- `YieldsFrom` reads the supplied belief and free-energy functions only at
the turn index itself. -/
theorem yieldsFrom_congr_at
    {S O U : Type u} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {T : ℕ} (x : Trial S O U T)
    (bel bel' : Policy U T → ℕ → Option (Belief S))
    (F F' : Policy U T → ℕ → EReal) (t : ℕ) (ht : t < T)
    (hb : ∀ π, bel π t = bel' π t) (hF : ∀ π, F π t = F' π t)
    (r : TurnOutput U) :
    x.YieldsFrom bel F t ht r ↔ x.YieldsFrom bel' F' t ht r := by
  simp only [Trial.YieldsFrom, Trial.SettledFrom, Trial.SelectsFrom,
    Trial.actionMassFrom, Trial.precisionErrorFrom, Trial.posteriorFrom,
    Trial.priorFrom, Trial.gFrom, hb, hF]

/-- A soft turn at step `t` reads the soft-input stream only through step
`t`.  Later inputs cannot change either its settled precision or selected
action. -/
theorem softYields_congr_upTo
    {S O U Ω : Type u} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] [Fintype Ω] {T : ℕ}
    (x : Trial S O U T) (K : S → Ω → ℝ) (hK : ∀ s o, 0 ≤ K s o)
    (ξ ξ' : ℕ → Ω → ℝ) (t : ℕ) (ht : t < T)
    (h : ∀ τ ≤ t, ξ τ = ξ' τ) (r : TurnOutput U) :
    x.SoftYields K hK ξ t ht r ↔ x.SoftYields K hK ξ' t ht r := by
  apply yieldsFrom_congr_at x
  · intro π
    exact x.softBeliefUnder_congr_upTo K hK ξ ξ' π t h
  · intro π
    exact x.softFreeEnergy_congr_upTo K hK ξ ξ' π t h

/-- Forward bound form used when extending a finite run prefix. -/
theorem softYields_of_congr_upTo
    {S O U Ω : Type u} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] [Fintype Ω] {T : ℕ}
    (x : Trial S O U T) (K : S → Ω → ℝ) (hK : ∀ s o, 0 ≤ K s o)
    (ξ ξ' : ℕ → Ω → ℝ) (t : ℕ) (ht : t < T)
    (h : ∀ τ ≤ t, ξ τ = ξ' τ) (r : TurnOutput U)
    (hr : x.SoftYields K hK ξ t ht r) :
    x.SoftYields K hK ξ' t ht r :=
  (softYields_congr_upTo x K hK ξ ξ' t ht h r).mp hr

/-- The precise existence claim to be discharged by finite prefix recursion.
It is kept as a genuine proposition until that recursion is packaged without
adding an inhabitance assumption for upper turn outputs. -/
def DeepRunWithHabitExists (L : Link O₂ S₁)
    (LE : HabitLink O₂ (Policy U₁ T₁)) (x₂ : Trial S₂ O₂ U₂ T₂)
    (c₁ : Concentrations S₁ O₁ U₁ T₁) (β₁ : PolicyTemperature)
    (hT₁ : 0 < T₁) : Prop :=
  Nonempty (DeepRunWithHabit L LE x₂ c₁ β₁ hT₁)

/-- P-RUN-1's constructor statement.  Its hypotheses are local and
satisfiable: upper and lower runs are supplied one step at a time, while the
third hypothesis states the normalization currently missing from the API. -/
def NonemptyDeepRunWithHabitStatement : Prop :=
  ∀ (L : Link O₂ S₁) (LE : HabitLink O₂ (Policy U₁ T₁))
    (x₂ : Trial S₂ O₂ U₂ T₂) (c₁ : Concentrations S₁ O₁ U₁ T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁),
    UpperTurnExists L x₂ →
      LowerRunExists (S₁ := S₁) (O₁ := O₁) (U₁ := U₁) L LE β₁ hT₁ →
      PredictedOutcomeIsDistribution L x₂ →
        DeepRunWithHabitExists L LE x₂ c₁ β₁ hT₁

#print axioms linkedPredictedOutcome_congr_before
#print axioms yieldsFrom_congr_at
#print axioms softYields_congr_upTo
#print axioms softYields_of_congr_upTo

end DarkTower.WarMachine
