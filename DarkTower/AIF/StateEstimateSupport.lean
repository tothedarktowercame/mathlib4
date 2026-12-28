import DarkTower.AIF.DeepTrial

/-!
# Support of the initial-state estimate

The final state estimate is retrospective: `softSmoothedMass` uses all
observations through the trial horizon, then `softStateEstimate` averages the
smoothed beliefs over policies.  Nevertheless smoothing cannot give mass at
step zero to a state that had zero initial prior mass, because the forward
factor at step zero contains `q₀` multiplicatively.
-/

namespace DarkTower.AIF

open DarkTower.AIF.PolicyPrecision

universe u

variable {S O U Ω : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
  [Fintype Ω] {T : ℕ}

omit [Fintype U] [DecidableEq U] in
/-- Under every policy, the retrospective smoothed mass at step zero vanishes
where the model's initial prior vanishes. -/
theorem Trial.softSmoothedMass_zero_of_q₀_zero
    (x : Trial S O U T) (K : S → Ω → ℝ) (_hK : ∀ s o, 0 ≤ K s o)
    (ξ : ℕ → Ω → ℝ) (π : Policy U T) (s : S)
    (hs : x.gen.model.q₀ s = 0) :
    x.softSmoothedMass K ξ π 0 s = 0 := by
  unfold Trial.softSmoothedMass
  split_ifs
  · rfl
  · unfold Smoothing.smoothed
    simp [Smoothing.fwd, Trial.streamLikelihood, hs]

omit [DecidableEq U] in
/-- The policy-averaged retrospective estimate of the initial state has no
mass outside the support of the initial prior. -/
theorem Trial.softStateEstimate_zero_of_q₀_zero
    (x : Trial S O U T) (K : S → Ω → ℝ) (hK : ∀ s o, 0 ≤ K s o)
    (ξ : ℕ → Ω → ℝ) (s : S) (hs : x.gen.model.q₀ s = 0) :
    x.softStateEstimate K hK ξ 0 s = 0 := by
  unfold Trial.softStateEstimate
  apply Finset.sum_eq_zero
  intro π _
  rw [x.softSmoothedMass_zero_of_q₀_zero K hK ξ π s hs, mul_zero]

/-- A hard-observation trial run inherits the same support restriction. -/
theorem TrialRun.stateEstimate_zero_of_q₀_zero
    {x : Trial S O U T} (r : TrialRun x) (s : S)
    (hs : x.gen.model.q₀ s = 0) :
    r.stateEstimate 0 s = 0 := by
  unfold TrialRun.stateEstimate
  exact x.softStateEstimate_zero_of_q₀_zero x.gen.model.A
    x.gen.model.A_nonneg (pointStream r.obs) s hs

/-- For a linked lower trial, the support restriction is stated directly in
terms of the descended upper prediction that replaces its initial prior. -/
theorem TrialRun.lower_stateEstimate_zero_of_descend_zero
    {O₂ S₁ O₁ U₁ : Type u} {T₁ : ℕ} [Fintype O₂]
    [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁]
    [Fintype U₁] [DecidableEq U₁] [Nonempty S₁] [Nonempty O₁]
    (L : Link O₂ S₁) (c : Concentrations S₁ O₁ U₁ T₁)
    (β : PolicyTemperature) (hT : 0 < T₁)
    (P : O₂ → ℝ) (hP : ∀ o, 0 ≤ P o) (hPsum : ∑ o, P o = 1)
    (r : TrialRun (L.lowerTrialFrom c β hT P hP hPsum)) (s : S₁)
    (hs : L.descend P s = 0) :
    r.stateEstimate 0 s = 0 := by
  apply r.stateEstimate_zero_of_q₀_zero s
  unfold Link.lowerTrialFrom Link.lowerTrial
  rw [Trial.withInitial_q₀]
  exact hs

#print axioms Trial.softStateEstimate_zero_of_q₀_zero
#print axioms TrialRun.stateEstimate_zero_of_q₀_zero
#print axioms TrialRun.lower_stateEstimate_zero_of_descend_zero

end DarkTower.AIF
