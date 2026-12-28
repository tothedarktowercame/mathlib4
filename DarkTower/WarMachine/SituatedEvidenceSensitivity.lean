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

/-- Every policy has the same explicit step-zero belief under a point
message; policy actions have not yet been applied. -/
theorem pointMessage_belief_p (ω : Finset Bool)
    (π : Policy (Move (Fin 2) (Fin 2)) 1) {b}
    (hb : x.softBeliefUnder K hK (pointMessage ω) π 0 = some b) :
    b.p = fun s =>
      (if ω = s.finish then 1 else 1 / 10) * x.gen.model.q₀ s / (13 / 40) := by
  have hm : (x.softBeliefUnder K hK (pointMessage ω) π 0).map (·.p) =
      some (fun s =>
        (if ω = s.finish then 1 else 1 / 10) * x.gen.model.q₀ s / (13 / 40)) := by
    change (softBayes K hK noTransition noTransition_nonneg
      (pointMessage ω 0) (initialBeliefAsBelief x.gen.model)).map (·.p) = _
    rw [softBayes_p, predictedState_noTransition, initialBeliefAsBelief_p]
    change softUpdate K (pointMessage ω 0) x.gen.model.q₀ = _
    exact pointMessage_update ω
  rw [hb] at hm
  exact Option.some.inj hm

/-- A situated build move transfers the old finish marginal exactly to the
new start marginal, independently of the move and new finish prediction. -/
theorem transition_start_marginal (m : Move (Fin 2) (Fin 2))
    (q : SituatedBuildState Bool (Fin 2) (Fin 2) Bool → ℝ)
    (ω : Finset Bool) :
    (∑ s', if s'.start = ω then
      ∑ s, x.gen.model.B m s s' * q s else 0) =
    ∑ s, if s.finish = ω then q s else 0 := by
  have hif (s' : SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :
      (if s'.start = ω then ∑ s, x.gen.model.B m s s' * q s else 0) =
      ∑ s, if s'.start = ω then x.gen.model.B m s s' * q s else 0 := by
    by_cases h : s'.start = ω <;> simp [h]
  simp_rw [hif]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have hmul (s' : SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :
      (if s'.start = ω then x.gen.model.B m s s' * q s else 0) =
      (if s'.start = ω then x.gen.model.B m s s' else 0) * q s := by
    by_cases h : s'.start = ω <;> simp [h]
  simp_rw [hmul]
  rw [← Finset.sum_mul]
  have hrow : (∑ s', if s'.start = ω then x.gen.model.B m s s' else 0) =
      if s.finish = ω then 1 else 0 := by
    change (∑ s', if s'.start = ω then
      situatedBuildKernel EndPrediction.uniformFixture m s s' else 0) = _
    by_cases hw : s.finish = ω
    · rw [if_pos hw, ← situatedBuildKernel_rowsum EndPrediction.uniformFixture m s]
      apply Finset.sum_congr rfl
      intro s' _
      by_cases hs : s'.start = ω
      · simp [hs]
      · rw [if_neg hs]
        unfold situatedBuildKernel
        rw [if_neg]
        intro heq
        exact hs (heq.trans hw)
    · rw [if_neg hw]
      apply Finset.sum_eq_zero
      intro s' _
      by_cases hs : s'.start = ω
      · rw [if_pos hs]
        unfold situatedBuildKernel
        rw [if_neg]
        intro heq
        exact hw (heq.symm.trans hs)
      · rw [if_neg hs]
  rw [hrow]
  split_ifs <;> simp

/-- Each latent finish has initial marginal `1/4` in the fixture. -/
theorem q0_finish_mass (ω : Finset Bool) :
    (∑ s, if s.finish = ω then x.gen.model.q₀ s else 0) = 1 / 4 := by
  unfold x situatedOpenBuildTrial Readers.situatedOpenModel hiddenMass
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp [SituatedBuildState.start, SituatedBuildState.finish,
    SituatedBuildState.build, EndPrediction.uniformFixture,
    CascadeBuild.start]
  norm_num
  change (∑ a : Finset Bool, ∑ p : Partial (Fin 2) (Fin 2),
    if a = ∅ ∧ p = CascadeBuild.start then (1 / 4 : ℝ) else 0) = 1 / 4
  have hi (a : Finset Bool) :
      (∑ p : Partial (Fin 2) (Fin 2),
        if a = ∅ ∧ p = CascadeBuild.start then (1 / 4 : ℝ) else 0) =
      if a = ∅ then 1 / 4 else 0 := by
    by_cases ha : a = ∅ <;> simp [ha, Finset.sum_ite_eq']
  simp_rw [hi]
  simp [Finset.sum_ite_eq']

/-- The point-message posterior assigns `10/13` to its named finish and
`1/13` to every other finish. -/
theorem pointMessage_belief_finish_mass (ω target : Finset Bool)
    (π : Policy (Move (Fin 2) (Fin 2)) 1) {b}
    (hb : x.softBeliefUnder K hK (pointMessage ω) π 0 = some b) :
    (∑ s, if s.finish = target then b.p s else 0) =
      if target = ω then 10 / 13 else 1 / 13 := by
  rw [pointMessage_belief_p ω π hb]
  by_cases h : target = ω
  · rw [if_pos h]
    have hterm (s : SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :
        (if s.finish = target then
          (if ω = s.finish then (1 : ℝ) else 1 / 10) * x.gen.model.q₀ s / (13 / 40)
          else 0) = (40 / 13) *
            (if s.finish = target then x.gen.model.q₀ s else 0) := by
      by_cases hst : s.finish = target
      · have how : ω = s.finish := h.symm.trans hst.symm
        simp [hst, how]
        ring
      · simp [hst]
    simp_rw [hterm]
    rw [← Finset.mul_sum, q0_finish_mass]
    norm_num
  · have hne : ω ≠ target := Ne.symm h
    rw [if_neg h]
    have hterm (s : SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :
        (if s.finish = target then
          (if ω = s.finish then (1 : ℝ) else 1 / 10) * x.gen.model.q₀ s / (13 / 40)
          else 0) = (4 / 13) *
            (if s.finish = target then x.gen.model.q₀ s else 0) := by
      by_cases hst : s.finish = target
      · simp [hst, hne]
        ring
      · simp [hst]
    simp_rw [hterm]
    rw [← Finset.mul_sum, q0_finish_mass]
    norm_num

private theorem pointPosterior_sum (ω : Finset Bool)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) :
    (∑ π, (x.posteriorFrom (x.softBeliefUnder K hK (pointMessage ω))
      (x.softFreeEnergy K hK (pointMessage ω)) (out 0).temperature 0 π).toReal) = 1 := by
  apply PrecisionExists.sum_toReal_posterior
  · exact fun π => x.softFreeEnergy_ne_bot K hK (pointMessage ω) π 0
  · exact fun π => x.gFrom_ne_bot _ π 0
  · refine ⟨policy, (PrecisionExists.weightOf_ne_zero_iff _ _ _).2
      ⟨policy_habit_pos.ne', freeEnergy_zero_ne_top (pointMessage ω),
        g_zero_ne_top (pointMessage ω)⟩⟩

/-- Marginalizing the situated outcome likelihood over outcomes with start
`ω` recovers the predicted-state marginal at start `ω`. -/
theorem outcome_start_marginal (ξ : ℕ → Finset Bool → ℝ)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) (ω : Finset Bool) :
    (∑ o : SituatedOpenOutcome Bool (Fin 2) (Fin 2),
      if o.1.1 = ω then x.predictedOutcomeAt K hK ξ out 1 o else 0) =
    ∑ s, if s.start = ω then x.predictedStateAt K hK ξ out 1 s else 0 := by
  unfold Trial.predictedOutcomeAt
  have hif (o : SituatedOpenOutcome Bool (Fin 2) (Fin 2)) :
      (if o.1.1 = ω then
        ∑ s, x.gen.model.A s o * x.predictedStateAt K hK ξ out 1 s else 0) =
      ∑ s, if o.1.1 = ω then
        x.gen.model.A s o * x.predictedStateAt K hK ξ out 1 s else 0 := by
    by_cases h : o.1.1 = ω <;> simp [h]
  simp_rw [hif]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have hmul (o : SituatedOpenOutcome Bool (Fin 2) (Fin 2)) :
      (if o.1.1 = ω then x.gen.model.A s o *
        x.predictedStateAt K hK ξ out 1 s else 0) =
      (if o.1.1 = ω then x.gen.model.A s o else 0) *
        x.predictedStateAt K hK ξ out 1 s := by
    by_cases h : o.1.1 = ω <;> simp [h]
  simp_rw [hmul]
  rw [← Finset.sum_mul]
  have hA : (∑ o, if o.1.1 = ω then x.gen.model.A s o else 0) =
      if s.start = ω then 1 else 0 := by
    by_cases hs : s.start = ω
    · rw [if_pos hs, ← x.gen.model.A_colsum s]
      apply Finset.sum_congr rfl
      intro o _
      by_cases ho : o.1.1 = ω
      · simp [ho]
      · rw [if_neg ho]
        change 0 = Readers.situatedReadersFixture.situatedOpenA s o
        unfold Readers.situatedOpenA
        rw [if_neg]
        · simp
        · intro heq
          exact ho ((congrArg Prod.fst heq).trans hs)
    · rw [if_neg hs]
      apply Finset.sum_eq_zero
      intro o _
      by_cases ho : o.1.1 = ω
      · rw [if_pos ho]
        change Readers.situatedReadersFixture.situatedOpenA s o = 0
        unfold Readers.situatedOpenA
        rw [if_neg]
        · simp
        · intro heq
          exact hs ((congrArg Prod.fst heq).symm.trans ho)
      · rw [if_neg ho]
  rw [hA]
  split_ifs <;> simp

private theorem predictedState_start_mass (message target : Finset Bool)
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) :
    (∑ s, if s.start = target then
      x.predictedStateAt K hK (pointMessage message) out 1 s else 0) =
    if target = message then 10 / 13 else 1 / 13 := by
  simp only [Trial.predictedStateAt, dif_pos (by norm_num : 0 < 1)]
  have hzero (i : Fin 1) : i = 0 := Subsingleton.elim _ _
  simp_rw [hzero]
  have hif (s' : SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :
      (if s'.start = target then
        ∑ π, (x.posteriorFrom (x.softBeliefUnder K hK (pointMessage message))
          (x.softFreeEnergy K hK (pointMessage message)) (out 0).temperature 0 π).toReal *
          ∑ s, x.gen.model.B (x.actionAt π 0) s s' *
            x.softMass K hK (pointMessage message) π 0 s else 0) =
      ∑ π, if s'.start = target then
        (x.posteriorFrom (x.softBeliefUnder K hK (pointMessage message))
          (x.softFreeEnergy K hK (pointMessage message)) (out 0).temperature 0 π).toReal *
          ∑ s, x.gen.model.B (x.actionAt π 0) s s' *
            x.softMass K hK (pointMessage message) π 0 s else 0 := by
    by_cases h : s'.start = target
    · rw [if_pos h]
      simp only [if_pos h]
    · rw [if_neg h]
      simp only [if_neg h, Finset.sum_const_zero]
  simp_rw [hif]
  rw [Finset.sum_comm]
  have hπ (π : Policy (Move (Fin 2) (Fin 2)) 1) :
      (∑ s', if s'.start = target then
        (x.posteriorFrom (x.softBeliefUnder K hK (pointMessage message))
          (x.softFreeEnergy K hK (pointMessage message)) (out 0).temperature 0 π).toReal *
          ∑ s, x.gen.model.B (x.actionAt π 0) s s' *
            x.softMass K hK (pointMessage message) π 0 s else 0) =
      (x.posteriorFrom (x.softBeliefUnder K hK (pointMessage message))
        (x.softFreeEnergy K hK (pointMessage message)) (out 0).temperature 0 π).toReal *
        (if target = message then 10 / 13 else 1 / 13) := by
    have hp (s' : SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :
        (if s'.start = target then
          (x.posteriorFrom (x.softBeliefUnder K hK (pointMessage message))
            (x.softFreeEnergy K hK (pointMessage message)) (out 0).temperature 0 π).toReal *
            ∑ s, x.gen.model.B (x.actionAt π 0) s s' *
              x.softMass K hK (pointMessage message) π 0 s else 0) =
        (x.posteriorFrom (x.softBeliefUnder K hK (pointMessage message))
          (x.softFreeEnergy K hK (pointMessage message)) (out 0).temperature 0 π).toReal *
          (if s'.start = target then
            ∑ s, x.gen.model.B (x.actionAt π 0) s s' *
              x.softMass K hK (pointMessage message) π 0 s else 0) := by
      by_cases h : s'.start = target <;> simp [h]
    simp_rw [hp]
    rw [← Finset.mul_sum]
    congr 1
    rw [transition_start_marginal]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      (x.softBeliefUnder_isSome_of_pos K hK (pointMessage message)
        (fun s ω => softEndKernel_pos (by norm_num : (0 : ℝ) < 1 / 10) s ω) π 0)
    simp only [Trial.softMass, hb]
    exact pointMessage_belief_finish_mass message target π hb
  simp_rw [hπ]
  rw [← Finset.sum_mul, pointPosterior_sum]
  simp

/-- Two distinct point messages give the exact, distinct next-start
marginals `10/13` and `1/13`, independently of the proposed build move. -/
theorem stepOne_start_mass_of_point_message
    (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2)))
    (ω ω' : Finset Bool) (hne : ω ≠ ω') :
    (∑ o : SituatedOpenOutcome Bool (Fin 2) (Fin 2),
      if o.1.1 = ω then
        x.predictedOutcomeAt K hK (pointMessage ω) out 1 o else 0) = 10 / 13 ∧
    (∑ o : SituatedOpenOutcome Bool (Fin 2) (Fin 2),
      if o.1.1 = ω then
        x.predictedOutcomeAt K hK (pointMessage ω') out 1 o else 0) = 1 / 13 := by
  constructor
  · rw [outcome_start_marginal, predictedState_start_mass, if_pos rfl]
  · rw [outcome_start_marginal, predictedState_start_mass, if_neg hne]

#print axioms stepOne_start_mass_of_point_message

#print axioms transition_start_marginal
#print axioms pointMessage_belief_p

#print axioms pointMessage_update

#print axioms pointMessage_evidence

end DarkTower.WarMachine.SituatedEvidenceSensitivity
