import DarkTower.WarMachine.SituatedReturnActionFixture
import DarkTower.WarMachine.SituatedFixtureSettlesLower

/-!
# Equal step-zero free energy for the situated return fixture

The count fixture has a likelihood which is uniform in both state and outcome,
and its likelihood novelty is uniform as well.  Thus its one-step expected
free energy is independent of the action policy, even though its leaky
transition depends on the action.  Step-zero variational free energy is
policy-independent by construction.  The return preference in this fixture is
therefore supplied only by the handed habit.
-/

namespace DarkTower.WarMachine.SituatedReturnEqualEFE

open DarkTower.AIF
open DarkTower.AIF.PolicyRollout
open DarkTower.AIF.PolicyPrecision
open DarkTower.AIF.CascadeBuild
open ActiveInferenceProfileDeepExample
open SituatedReturnActionFixture

abbrev PlanOutcome := SituatedOpenOutcome Bool (Fin 2) (Fin 2)
abbrev ActionPolicy := Policy (Finset (Fin 2)) 1

section Uniform

variable {S O U : Type} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U] [Nonempty S]

private theorem predictedOutcome_eq_of_uniform
    (M : ForwardModel S O U) (a : O → ℝ)
    (hA : ∀ s o, M.A s o = a o) (σ : ℕ → U) (n : ℕ) (o : O) :
    predictedOutcome M σ n o = a o := by
  unfold predictedOutcome
  simp_rw [hA]
  rw [← Finset.mul_sum, rolloutState_sum, mul_one]

private theorem rowEntropy_eq_of_uniform
    (M : ForwardModel S O U) (a : O → ℝ)
    (hA : ∀ s o, M.A s o = a o) (s s' : S) :
    PolicyHorizon.rowEntropy M s = PolicyHorizon.rowEntropy M s' := by
  simp [PolicyHorizon.rowEntropy, hA]

private theorem stepAmbiguity_eq_of_uniform
    (M : ForwardModel S O U) (a : O → ℝ)
    (hA : ∀ s o, M.A s o = a o) (σ σ' : ℕ → U) (n : ℕ) :
    PolicyHorizon.stepAmbiguity M σ n = PolicyHorizon.stepAmbiguity M σ' n := by
  let H := PolicyHorizon.rowEntropy M (Classical.choice inferInstance)
  have hH : ∀ s, PolicyHorizon.rowEntropy M s = H := by
    intro s
    exact rowEntropy_eq_of_uniform M a hA s _
  unfold PolicyHorizon.stepAmbiguity
  simp_rw [hH]
  calc
    ∑ x, rolloutState M σ n x * H = (∑ x, rolloutState M σ n x) * H := by
      rw [Finset.sum_mul]
    _ = H := by rw [rolloutState_sum, one_mul]
    _ = (∑ x, rolloutState M σ' n x) * H := by rw [rolloutState_sum, one_mul]
    _ = ∑ x, rolloutState M σ' n x * H := by rw [Finset.sum_mul]

private theorem stepTerm_eq_of_uniform
    (M : ForwardModel S O U) (a : O → ℝ)
    (hA : ∀ s o, M.A s o = a o) (σ σ' : ℕ → U) (n : ℕ)
    (C : ℕ → O → ℝ) :
    PolicyHorizon.stepTerm M σ n C = PolicyHorizon.stepTerm M σ' n C := by
  unfold PolicyHorizon.stepTerm PolicyHorizon.stepRisk
  simp_rw [predictedOutcome_eq_of_uniform M a hA]
  rw [stepAmbiguity_eq_of_uniform M a hA]

private theorem expectedFreeEnergy_eq_of_uniform
    (M : ForwardModel S O U) (a : O → ℝ)
    (hA : ∀ s o, M.A s o = a o) (π π' : Policy U 1)
    (C : Preference O) :
    DarkTower.AIF.expectedFreeEnergy M (by norm_num) π C =
      DarkTower.AIF.expectedFreeEnergy M (by norm_num) π' C := by
  unfold DarkTower.AIF.expectedFreeEnergy PolicyHorizon.horizonEFE
  apply Finset.sum_congr rfl
  intro τ _
  exact stepTerm_eq_of_uniform M a hA _ _ _ _

private theorem noveltyFrom_eq_of_uniform
    (x : Trial S O U 1) (a : O → ℝ) (w : O → ℝ)
    (hA : ∀ s o, x.gen.model.A s o = a o)
    (hW : ∀ o s, x.novelty o s = w o)
    (b : Belief S) (π π' : Policy U 1) :
    x.noveltyFrom b π 0 (by norm_num) =
      x.noveltyFrom b π' 0 (by norm_num) := by
  unfold Trial.noveltyFrom Trial.noveltyStep
  apply Finset.sum_congr rfl
  intro τ _
  have hinner : ∀ s,
      (∑ o', (planningModel x.gen.model b).A s o' * x.novelty o' s) =
        ∑ o', a o' * w o' := by
    intro s
    apply Finset.sum_congr rfl
    intro o _
    simp [hA, hW]
  simp_rw [hinner]
  let W := ∑ o', a o' * w o'
  calc
    ∑ s, rolloutState (planningModel x.gen.model b)
        (policySeq (Nat.sub_pos_of_lt (by norm_num)) (restOfPolicy π 0)) (τ.val + 1) s * W =
        (∑ s, rolloutState (planningModel x.gen.model b)
          (policySeq (Nat.sub_pos_of_lt (by norm_num)) (restOfPolicy π 0)) (τ.val + 1) s) * W := by
          rw [Finset.sum_mul]
    _ = W := by rw [rolloutState_sum, one_mul]
    _ = (∑ s, rolloutState (planningModel x.gen.model b)
          (policySeq (Nat.sub_pos_of_lt (by norm_num)) (restOfPolicy π' 0)) (τ.val + 1) s) * W := by
          rw [rolloutState_sum, one_mul]
    _ = ∑ s, rolloutState (planningModel x.gen.model b)
        (policySeq (Nat.sub_pos_of_lt (by norm_num)) (restOfPolicy π' 0)) (τ.val + 1) s * W := by
          rw [Finset.sum_mul]

private theorem gFrom_zero_eq_of_uniform
    (x : Trial S O U 1) {Ω : Type*} [Fintype Ω]
    (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ)
    (a : O → ℝ) (w : O → ℝ)
    (hA : ∀ s o, x.gen.model.A s o = a o)
    (hW : ∀ o s, x.novelty o s = w o)
    (π π' : Policy U 1) :
    x.gFrom (x.softBeliefUnder K hK ξ) π 0 =
      x.gFrom (x.softBeliefUnder K hK ξ) π' 0 := by
  have hb : x.softBeliefUnder K hK ξ π 0 =
      x.softBeliefUnder K hK ξ π' 0 := rfl
  unfold Trial.gFrom
  rw [hb]
  cases h : x.softBeliefUnder K hK ξ π' 0 with
  | none => rfl
  | some b =>
      simp only [dif_pos (by norm_num : 0 < 1)]
      rw [expectedFreeEnergy_eq_of_uniform (planningModel x.gen.model b) a
          (by simpa using hA) (restOfPolicy π 0) (restOfPolicy π' 0),
        noveltyFrom_eq_of_uniform x a w hA hW b π π']

end Uniform

noncomputable def lowerTrial
    (c : Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1)
    (β₁ : PolicyTemperature) (P : PlanOutcome → ℝ)
    (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1) :=
  lowerTrialWithHandedHabit
    (situatedJoin (X := Bool) (1 / 10) (by norm_num))
    (situatedCascadeHabitLink squares returnHabit)
    c β₁ (by norm_num) P hP hsum

section InitialCounts

variable (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o)
  (hsum : ∑ o, P o = 1) (β₁ : PolicyTemperature) (obs : ℕ → Fin 3)

noncomputable abbrev fixtureTrial := lowerTrial actionCounts β₁ P hP hsum

theorem softFreeEnergy_zero_eq (π π' : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).softFreeEnergy
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0 =
      (fixtureTrial P hP hsum β₁).softFreeEnergy
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π' 0 := rfl

private theorem x_A_uniform (s : Finset Bool) (o : Fin 3) :
    (fixtureTrial P hP hsum β₁).gen.model.A s o = 1 / 3 := by
  change actionCounts.model.A s o = 1 / 3
  simp [actionCounts, Concentrations.model, constantA]

private theorem x_novelty_uniform (o : Fin 3) (s : Finset Bool) :
    (fixtureTrial P hP hsum β₁).novelty o s = 1 / 3 := by
  change (1 / (1 : ℝ) - 1 / ∑ _o' : Fin 3, (1 : ℝ)) / 2 = 1 / 3
  norm_num

theorem gFrom_zero_eq (π π' : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).gFrom
        ((fixtureTrial P hP hsum β₁).softBeliefUnder
          (fixtureTrial P hP hsum β₁).gen.model.A
          (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π 0 =
      (fixtureTrial P hP hsum β₁).gFrom
        ((fixtureTrial P hP hsum β₁).softBeliefUnder
          (fixtureTrial P hP hsum β₁).gen.model.A
          (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π' 0 := by
  let x := fixtureTrial P hP hsum β₁
  exact gFrom_zero_eq_of_uniform x x.gen.model.A x.gen.model.A_nonneg (pointStream obs)
    (fun _ : Fin 3 => 1 / 3) (fun _ : Fin 3 => 1 / 3)
    (x_A_uniform P hP hsum β₁) (x_novelty_uniform P hP hsum β₁) π π'

theorem softFreeEnergy_zero_ne_top (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).softFreeEnergy
      (fixtureTrial P hP hsum β₁).gen.model.A
      (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0 ≠ ⊤ := by
  let x := fixtureTrial P hP hsum β₁
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (x.softBeliefUnder_isSome_of_pos
      (K := x.gen.model.A) (hK := x.gen.model.A_nonneg) (ξ := pointStream obs)
      (fun s o => by
        change 0 < (fixtureTrial P hP hsum β₁).gen.model.A s o
        rw [x_A_uniform P hP hsum β₁]
        norm_num) π 0)
  exact x.softFreeEnergy_ne_top_of_some x.gen.model.A x.gen.model.A_nonneg
    (pointStream obs) π 0 hb

theorem softFreeEnergy_zero_ne_bot (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).softFreeEnergy
      (fixtureTrial P hP hsum β₁).gen.model.A
      (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0 ≠ ⊥ :=
  (fixtureTrial P hP hsum β₁).softFreeEnergy_ne_bot
    (fixtureTrial P hP hsum β₁).gen.model.A
    (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs) π 0

theorem gFrom_zero_ne_top (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).gFrom
      ((fixtureTrial P hP hsum β₁).softBeliefUnder
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π 0 ≠ ⊤ := by
  let x := fixtureTrial P hP hsum β₁
  rw [gFrom_zero_eq P hP hsum β₁ obs π SituatedReturnActionFixture.returnPolicy]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (x.softBeliefUnder_isSome_of_pos
      (K := x.gen.model.A) (hK := x.gen.model.A_nonneg) (ξ := pointStream obs)
      (fun s o => by
        change 0 < (fixtureTrial P hP hsum β₁).gen.model.A s o
        rw [x_A_uniform P hP hsum β₁]
        norm_num) SituatedReturnActionFixture.returnPolicy 0)
  unfold Trial.gFrom
  rw [hb]
  simp only [dif_pos (by norm_num : 0 < 1)]
  obtain ⟨g, hg⟩ := SituatedFixtureSettlesLower.expectedFreeEnergy_coe_of_pos
    (planningModel x.gen.model b) (by norm_num)
    (restOfPolicy SituatedReturnActionFixture.returnPolicy 0) (x.gen.C.shift 0)
    (by intro τ o; change 0 < actionCounts.c o / ∑ o', actionCounts.c o'; norm_num [actionCounts])
  rw [hg, ← EReal.coe_sub]
  exact EReal.coe_ne_top _

theorem gFrom_zero_ne_bot (π : ActionPolicy) :
    (fixtureTrial P hP hsum β₁).gFrom
      ((fixtureTrial P hP hsum β₁).softBeliefUnder
        (fixtureTrial P hP hsum β₁).gen.model.A
        (fixtureTrial P hP hsum β₁).gen.model.A_nonneg (pointStream obs)) π 0 ≠ ⊥ := by
  let x := fixtureTrial P hP hsum β₁
  rw [gFrom_zero_eq P hP hsum β₁ obs π SituatedReturnActionFixture.returnPolicy]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (x.softBeliefUnder_isSome_of_pos
      (K := x.gen.model.A) (hK := x.gen.model.A_nonneg) (ξ := pointStream obs)
      (fun s o => by
        change 0 < (fixtureTrial P hP hsum β₁).gen.model.A s o
        rw [x_A_uniform P hP hsum β₁]
        norm_num) SituatedReturnActionFixture.returnPolicy 0)
  unfold Trial.gFrom
  rw [hb]
  simp only [dif_pos (by norm_num : 0 < 1)]
  obtain ⟨g, hg⟩ := SituatedFixtureSettlesLower.expectedFreeEnergy_coe_of_pos
    (planningModel x.gen.model b) (by norm_num)
    (restOfPolicy SituatedReturnActionFixture.returnPolicy 0) (x.gen.C.shift 0)
    (by intro τ o; change 0 < actionCounts.c o / ∑ o', actionCounts.c o'; norm_num [actionCounts])
  rw [hg, ← EReal.coe_sub]
  exact EReal.coe_ne_bot _

end InitialCounts

/-! ## What zero-rate stopped learning changes -/

section ZeroRate

variable {S O U : Type} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
  [Nonempty S] [Nonempty O] {T : ℕ}
  (c : Concentrations S O U T) {x : Trial S O U T}
  {sel : ℕ → ℕ} {test : (S → ℝ) → Prop}
  (r : StoppedReadingRun x sel test)

theorem learnFromStoppedReading_zero_a (o : O) (s : S) :
    (c.learnFromStoppedReading 0 (by norm_num) r).a.conc o s = c.a.conc o s := by
  unfold Concentrations.learnFromStoppedReading Concentrations.learnSoftUpTo
  rw [DirichletLearning.accumulate_conc]
  suffices (List.map (fun p => p.1 o * p.2 s)
      (x.softPairsUpTo x.gen.model.A x.gen.model.A_nonneg
        (pointStream r.obs) (pointStream r.obs) r.halt.stopTemperature
        r.halt.stop 0)).sum = 0 by rw [this, add_zero]
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  simp [Trial.softPairsUpTo]

theorem learnFromStoppedReading_zero_b (u : U) (s s' : S) :
    (c.learnFromStoppedReading 0 (by norm_num) r).b u s s' = c.b u s s' := by
  simp [Concentrations.learnFromStoppedReading, Concentrations.learnSoftUpTo]

theorem learnFromStoppedReading_zero_c (o : O) :
    (c.learnFromStoppedReading 0 (by norm_num) r).c o = c.c o := by
  simp [Concentrations.learnFromStoppedReading, Concentrations.learnSoftUpTo]

theorem learnFromStoppedReading_zero_e (π : Policy U T) :
    (c.learnFromStoppedReading 0 (by norm_num) r).e.weight π = c.e.weight π := by
  simp [Concentrations.learnFromStoppedReading, Concentrations.learnSoftUpTo,
    Habit.accumulate]

/-- Unlike the rate-scaled tables, the initial-state count always receives the
first-state estimate. -/
theorem learnFromStoppedReading_zero_d (s : S) :
    (c.learnFromStoppedReading 0 (by norm_num) r).d s =
      c.d s + x.softStateEstimateUpTo x.gen.model.A x.gen.model.A_nonneg
        (pointStream r.obs) r.halt.stopTemperature r.halt.stop 0 s := rfl

end ZeroRate

#print axioms softFreeEnergy_zero_eq
#print axioms gFrom_zero_eq

end DarkTower.WarMachine.SituatedReturnEqualEFE
