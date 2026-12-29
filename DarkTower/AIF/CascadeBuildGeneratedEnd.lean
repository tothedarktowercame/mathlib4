import DarkTower.AIF.CascadeBuildSituatedState
import DarkTower.AIF.PolicyRollout
import DarkTower.AIF.Construction

namespace DarkTower.AIF.CascadeBuild

open PolicyRollout
open scoped BigOperators

variable {V I J O : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] {T : ℕ}

/-- Mix the full action rollouts at the given partial build and start. -/
noncomputable def mixEnd (hT : 0 < T)
    (M : Finset V → ForwardModel (Finset V) O (Finset I))
    (w : Partial I J → Finset V → Policy (Finset I) T → ℝ)
    (hw : ∀ p s π, 0 ≤ w p s π) (hs : ∀ p s, ∑ π, w p s π = 1) :
    EndPrediction V I J where
  mass p s f := ∑ π, w p s π * rolloutState (M s) (policySeq hT π) T f
  nonneg p s f := Finset.sum_nonneg fun π _ =>
    mul_nonneg (hw p s π) (rolloutState_nonneg _ _ _ _)
  rowsum p s := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, rolloutState_sum, mul_one, hs]

/-- Exact cascade prediction. The leak-and-renormalize transition of
`WarMachine.ActiveInferenceProfileDeep.actionTransition_formula` is a
different model and is not substituted for `cascadeStep` here. -/
def GeneratedEnd (sq : I → DoubleSquare V) (hT : 0 < T)
    (M : Finset V → ForwardModel (Finset V) O (Finset I))
    (w : Partial I J → Finset V → Policy (Finset I) T → ℝ)
    (Q : EndPrediction V I J) : Prop :=
  (∀ s t, (M s).q₀ t = if t = s then 1 else 0) ∧
  (∀ s, (M s).B = cascadeStep sq) ∧
  (∀ p s π, 0 ≤ w p s π) ∧
  (∀ p s, ∑ π, w p s π = 1) ∧
  (∀ p s π, 0 < w p s π → GeneratesUnits sq s p.squares π) ∧
  ∀ p s f, Q.mass p s f = ∑ π, w p s π * rolloutState (M s) (policySeq hT π) T f

theorem mixEnd_generated (sq : I → DoubleSquare V) (hT : 0 < T)
    (M : Finset V → ForwardModel (Finset V) O (Finset I))
    (w : Partial I J → Finset V → Policy (Finset I) T → ℝ)
    (hstart : ∀ s t, (M s).q₀ t = if t = s then 1 else 0)
    (hstep : ∀ s, (M s).B = cascadeStep sq)
    (hw : ∀ p s π, 0 ≤ w p s π) (hs : ∀ p s, ∑ π, w p s π = 1)
    (hgen : ∀ p s π, 0 < w p s π → GeneratesUnits sq s p.squares π) :
    GeneratedEnd sq hT M w (mixEnd hT M w hw hs) :=
  ⟨hstart, hstep, hw, hs, hgen, fun _ _ _ => rfl⟩

namespace EmptyCascade

open ConstructionExample

noncomputable def model (s : Finset (Fin 2)) : ForwardModel (Finset (Fin 2)) Unit (Finset Bool) :=
  squareModel squares (fun _ _ => 1) (fun _ _ => zero_le_one) (by simp)
    (fun t => if t = s then 1 else 0) (by intro t; split_ifs <;> norm_num) (by simp)

noncomputable def weights (_ : Partial Bool Unit) (_ : Finset (Fin 2))
    (π : Policy (Finset Bool) 2) : ℝ :=
  if π = (fun _ => ∅) then 1 else 0

noncomputable def prediction : EndPrediction (Fin 2) Bool Unit :=
  mixEnd (by decide : 0 < 2) model weights
    (by intro p s π; unfold weights; split_ifs <;> norm_num)
    (by intro p s; simp [weights])

theorem generated : GeneratedEnd squares (by decide : 0 < 2) model weights prediction := by
  apply mixEnd_generated squares _ model weights (fun _ _ => rfl) (fun _ => rfl)
  intro p s π h
  by_cases he : π = (fun _ => ∅)
  · subst π
    exact generatesUnits_empty squares s p.squares
  · simp [weights, he] at h

theorem rows (p : Partial Bool Unit) (s f : Finset (Fin 2)) :
    prediction.mass p s f = if f = s then 1 else 0 := by
  have identity (t : Finset (Fin 2)) :
      (model s).B ∅ t f = if f = t then 1 else 0 := by
    exact cascadeStep_of_none squares ∅
      (Finset.Subset.antisymm (actionsNow_subset squares ∅ t) (Finset.empty_subset _)) f
  have roll (n : ℕ) :
      rolloutState (model s) (policySeq (by decide : 0 < 2) (fun _ => ∅)) n f =
        if f = s then 1 else 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rolloutState_succ]
      simp [policySeq, identity, ih]
  change (∑ π, weights p s π * rolloutState (model s) (policySeq (by decide : 0 < 2) π) 2 f) = _
  simp [weights, roll]

/-- Existence at the empty build, with every start predicting itself. -/
theorem witness (s : Finset (Fin 2)) :
    IsCascade squares s (start (ι := Bool) (J := Unit)).squares ∧
    GeneratedEnd squares (by decide : 0 < 2) model weights prediction ∧
    ∀ f, prediction.mass start s f = if f = s then 1 else 0 :=
  ⟨isCascade_empty squares s, generated, rows start s⟩

end EmptyCascade
end DarkTower.AIF.CascadeBuild
