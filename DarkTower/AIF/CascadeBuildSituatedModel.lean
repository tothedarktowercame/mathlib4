import DarkTower.AIF.CascadeBuildSituatedOutcome

/-!
# Situated cascade-build forward model

The model hands the visible `start` situation down with the current partial
cascade, keeps `finish` latent and predicts it through the supplied
`EndPrediction Q`, and otherwise retains the existing cascade-build state.
The uniform end prediction below is only a finite test fixture, not the War
Machine's model.  As explained in `CascadeBuildSituatedState`, the use of a
last-state message and a start/finish pair is the War Machine's variation on
the deep-model literature.
-/

namespace DarkTower.AIF.CascadeBuild

open DarkTower.AIF
open DarkTower.AIF.PolicyRollout

namespace Readers

variable {V I J E X : Type} [Fintype E] (Rd : Readers I J E X)

noncomputable local instance situatedBuildStateDecidableEq {V I J X : Type} :
    DecidableEq (SituatedBuildState V I J X) := Classical.decEq _

/-- The situated open forward model.  Initially the action run starts at
`σ₀`, the cascade is empty, the finish is predicted by `Q`, and the ordinary
hidden build facts follow `d`. -/
noncomputable def situatedOpenModel [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X]
    (Q : EndPrediction V I J) (σ₀ : Finset V)
    (d : Hidden I X → ℝ) (d_nonneg : ∀ h, 0 ≤ d h)
    (d_sum : ∑ h, d h = 1) :
    ForwardModel (SituatedBuildState V I J X)
      (SituatedOpenOutcome V I J) (Move I J) where
  B := situatedBuildKernel Q
  B_nonneg := situatedBuildKernel_nonneg Q
  B_rowsum := situatedBuildKernel_rowsum Q
  A := Rd.situatedOpenA
  A_nonneg := Rd.situatedOpenA_nonneg
  A_colsum := Rd.situatedOpenA_sum
  q₀ := fun s =>
    if s.start = σ₀ ∧ s.build.1 = start then
      Q.mass start σ₀ s.finish * d s.build.2
    else 0
  q₀_nonneg := fun s => by
    split_ifs
    · exact mul_nonneg (Q.nonneg _ _ _) (d_nonneg _)
    · exact le_rfl
  q₀_sum := by
    classical
    change (∑ s : Finset V × (Finset V × BuildState I J X),
      if s.1 = σ₀ ∧ s.2.2.1 = start then
        Q.mass start σ₀ s.2.1 * d s.2.2.2 else 0) = 1
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ a : Finset V, ∑ b : Finset V, ∑ c : BuildState I J X,
          (if a = σ₀ ∧ c.1 = start then Q.mass start σ₀ b * d c.2 else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [Fintype.sum_prod_type]
      _ = ∑ a : Finset V, ∑ b : Finset V, ∑ p : Partial I J, ∑ h : Hidden I X,
          (if a = σ₀ ∧ p = start then Q.mass start σ₀ b * d h else 0) := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [Fintype.sum_prod_type]
      _ = 1 := by
        have hinner (a b : Finset V) (p : Partial I J) :
            (∑ h : Hidden I X,
              if a = σ₀ ∧ p = start then Q.mass start σ₀ b * d h else 0) =
              if a = σ₀ ∧ p = start then Q.mass start σ₀ b else 0 := by
          by_cases hc : a = σ₀ ∧ p = start
          · simp only [if_pos hc, ← Finset.mul_sum, d_sum, mul_one]
          · simp only [if_neg hc, Finset.sum_const_zero]
        simp_rw [hinner]
        have hp (a b : Finset V) :
            (∑ p : Partial I J,
              if a = σ₀ ∧ p = start then Q.mass start σ₀ b else 0) =
              if a = σ₀ then Q.mass start σ₀ b else 0 := by
          by_cases ha : a = σ₀
          · simp [ha, Finset.sum_ite_eq']
          · simp [ha]
        simp_rw [hp]
        have hb (a : Finset V) :
            (∑ b : Finset V, if a = σ₀ then Q.mass start σ₀ b else 0) =
              if a = σ₀ then 1 else 0 := by
          by_cases ha : a = σ₀
          · simp [ha, Q.rowsum]
          · simp [ha]
        simp_rw [hb]
        simp [Finset.sum_ite_eq']

/-- Positive initial mass fixes the given start situation and empty initial
cascade. -/
theorem situatedOpenModel_q₀_start [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X]
    (Q : EndPrediction V I J) (σ₀ : Finset V)
    (d : Hidden I X → ℝ) (d_nonneg : ∀ h, 0 ≤ d h)
    (d_sum : ∑ h, d h = 1) {s : SituatedBuildState V I J X}
    (h : 0 < (Rd.situatedOpenModel Q σ₀ d d_nonneg d_sum).q₀ s) :
    s.start = σ₀ ∧ s.build.1 = start := by
  change 0 < (if s.start = σ₀ ∧ s.build.1 = start then
    Q.mass start σ₀ s.finish * d s.build.2 else 0) at h
  split_ifs at h with hs
  · exact hs
  · exact (lt_irrefl 0 h).elim

/-- The situated model uses the situated build kernel. -/
theorem situatedOpenModel_B [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X]
    (Q : EndPrediction V I J) (σ₀ : Finset V)
    (d : Hidden I X → ℝ) (d_nonneg : ∀ h, 0 ≤ d h)
    (d_sum : ∑ h, d h = 1) :
    (Rd.situatedOpenModel Q σ₀ d d_nonneg d_sum).B = situatedBuildKernel Q := rfl

/-- The situated model uses the situated open likelihood. -/
theorem situatedOpenModel_A [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype X] [DecidableEq X]
    (Q : EndPrediction V I J) (σ₀ : Finset V)
    (d : Hidden I X → ℝ) (d_nonneg : ∀ h, 0 ≤ d h)
    (d_sum : ∑ h, d h = 1) :
    (Rd.situatedOpenModel Q σ₀ d d_nonneg d_sum).A = Rd.situatedOpenA := rfl

/-! ## A concrete finite model -/

private noncomputable def situatedHiddenFixtureMass : Hidden (Fin 2) Bool → ℝ :=
  fun _ => 1 / 8

private theorem situatedHiddenFixtureMass_nonneg (h : Hidden (Fin 2) Bool) :
    0 ≤ situatedHiddenFixtureMass h := by norm_num [situatedHiddenFixtureMass]

private theorem situatedHiddenFixtureMass_sum :
    ∑ h, situatedHiddenFixtureMass h = 1 := by
  simp [situatedHiddenFixtureMass, Fintype.card_prod]

/-- A fully inhabited finite situated model used only as a test fixture. -/
noncomputable def situatedOpenModelFixture :
    ForwardModel (SituatedBuildState Bool (Fin 2) (Fin 2) Bool)
      (SituatedOpenOutcome Bool (Fin 2) (Fin 2)) (Move (Fin 2) (Fin 2)) :=
  situatedReadersFixture.situatedOpenModel EndPrediction.uniformFixture ∅
    situatedHiddenFixtureMass situatedHiddenFixtureMass_nonneg
    situatedHiddenFixtureMass_sum

private def modelFixtureHidden : Hidden (Fin 2) Bool := (fun _ => false, false)
private def modelFixtureState : SituatedBuildState Bool (Fin 2) (Fin 2) Bool :=
  (∅, ∅, (start, modelFixtureHidden))
private def modelFixtureWrongStart : SituatedBuildState Bool (Fin 2) (Fin 2) Bool :=
  ({false}, ∅, (start, modelFixtureHidden))

example : situatedOpenModelFixture.q₀ modelFixtureState = 1 / 32 := by
  simp [situatedOpenModelFixture, situatedOpenModel, modelFixtureState,
    modelFixtureHidden, situatedHiddenFixtureMass, EndPrediction.uniformFixture,
    SituatedBuildState.start, SituatedBuildState.finish, SituatedBuildState.build]
  norm_num

example : situatedOpenModelFixture.q₀ modelFixtureWrongStart = 0 := by
  simp [situatedOpenModelFixture, situatedOpenModel, modelFixtureWrongStart,
    modelFixtureHidden, SituatedBuildState.start, SituatedBuildState.build]

#print axioms situatedOpenModel_q₀_start
#print axioms situatedOpenModel_B
#print axioms situatedOpenModel_A

end Readers
end DarkTower.AIF.CascadeBuild
