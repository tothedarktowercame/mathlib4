import DarkTower.WarMachine.SituatedFixturePredictionOne

/-!
# Situated evidence changes the next-start prediction

A point last-state message reads the latent finish through the situated
join.  The exact matching finish receives likelihood one and every other
finish receives the fixture leak `1/10`.  The lemmas below expose the exact
Bayesian evidence and posterior finish marginal used by the step-one
prediction.
-/

namespace DarkTower.WarMachine.SituatedEvidenceSensitivity

set_option maxRecDepth 4096

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.WarMachine.CascadeBuild
open DarkTower.WarMachine.SituatedFixtureSettlesUpper

noncomputable def pointMessage (ω : Finset Bool) : ℕ → Finset Bool → ℝ :=
  fun t ω' => if t = 0 ∧ ω' = ω then 1 else 0

@[simp] theorem pointMessage_zero (ω ω' : Finset Bool) :
    pointMessage ω 0 ω' = if ω' = ω then 1 else 0 := by
  simp [pointMessage]

/-- The point message's evidence is `1/4 + 3·(1/4)(1/10) = 13/40`. -/
theorem pointMessage_evidence (ω : Finset Bool) :
    softEvidence K (pointMessage ω 0) x.gen.model.q₀ = 13 / 40 := by
  unfold K
  simp only [situatedJoin]
  unfold pointMessage
  simp only [true_and]
  change softEvidence (softEndKernel (1 / 10))
    (fun ω' => if ω' = ω then 1 else 0) x.gen.model.q₀ = 13 / 40
  unfold softEvidence
  simp_rw [softLikelihood_softEndKernel_point]
  unfold x
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp [situatedOpenBuildTrial, Readers.situatedOpenModel,
    hiddenMass,
    EndPrediction.uniformFixture, SituatedBuildState.start,
    SituatedBuildState.finish, SituatedBuildState.build,
    CascadeBuild.start]
  norm_num
  change (∑ a : Finset Bool, ∑ b : Finset Bool,
    ∑ p : Partial (Fin 2) (Fin 2),
      if a = ∅ ∧ p = CascadeBuild.start then
        (if ω = b then (1 / 4 : ℝ) else 1 / 40) else 0) = 13 / 40
  have hbuild (a b : Finset Bool) :
      (∑ p : Partial (Fin 2) (Fin 2),
        if a = ∅ ∧ p = CascadeBuild.start then
          (if ω = b then (1 / 4 : ℝ) else 1 / 40) else 0) =
        if a = ∅ then (if ω = b then 1 / 4 else 1 / 40) else 0 := by
    by_cases ha : a = ∅
    · simp [ha, Finset.sum_ite_eq']
    · simp [ha]
  simp_rw [hbuild]
  have hstart (b : Finset Bool) :
      (∑ a : Finset Bool,
        if a = ∅ then (if ω = b then (1 / 4 : ℝ) else 1 / 40) else 0) =
        if ω = b then 1 / 4 else 1 / 40 := by
    simp [Finset.sum_ite_eq']
  rw [Finset.sum_comm]
  simp_rw [hstart]
  have hcard : Fintype.card (Finset Bool) = 4 := by
    norm_num [Fintype.card_finset]
  rw [show (∑ f : Finset Bool, if ω = f then (1 / 4 : ℝ) else 1 / 40) =
      ∑ f : Finset Bool, (1 / 40 + if f = ω then 9 / 40 else 0) by
    apply Finset.sum_congr rfl
    intro f _
    by_cases h : f = ω
    · simp [h]
      norm_num
    · have hn : ω ≠ f := Ne.symm h
      simp [h, hn]
      ]
  simp [Finset.sum_add_distrib, hcard, Finset.sum_ite_eq']
  norm_num

/-- The exact state posterior produced by the point finish message. -/
theorem pointMessage_update (ω : Finset Bool) :
    softUpdate K (pointMessage ω 0) x.gen.model.q₀ =
      some (fun s =>
        (if ω = s.finish then 1 else 1 / 10) * x.gen.model.q₀ s / (13 / 40)) := by
  unfold softUpdate
  rw [pointMessage_evidence]
  simp only [show (13 / 40 : ℝ) ≠ 0 by norm_num, if_false]
  congr 2
  funext s
  unfold K pointMessage
  simp only [situatedJoin, true_and]
  rw [softLikelihood_softEndKernel_point]

#print axioms pointMessage_update

#print axioms pointMessage_evidence

end DarkTower.WarMachine.SituatedEvidenceSensitivity
