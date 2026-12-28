import DarkTower.WarMachine.SituatedFixtureSettlesUpper
import DarkTower.WarMachine.SituatedReturnDominance

/-!
# A one-move situated return plan fixture

This is an example fixture.  Its plan habit supports exactly one move, adding
square `1`.  It therefore demonstrates the hand-down and subsequent return,
not a choice between competing plan moves.
-/

namespace DarkTower.WarMachine.SituatedReturnPlanFixture

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision
open DarkTower.WarMachine.CascadeBuild

noncomputable local instance :
    DecidableEq (SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :=
  Classical.decEq _

local instance : Nonempty (Move (Fin 2) (Fin 2)) := ⟨.addSquare 1⟩

def addReturnSquarePolicy : Policy (Move (Fin 2) (Fin 2)) 1 :=
  fun _ => .addSquare 1

noncomputable def planHabit : Habit (Policy (Move (Fin 2) (Fin 2)) 1) where
  weight := fun π => if π = addReturnSquarePolicy then 1 else 0
  nonneg := by intro π; split_ifs <;> norm_num

theorem planHabit_policy_pos : 0 < planHabit.weight addReturnSquarePolicy := by
  simp [planHabit]

theorem planHabit_other_zero {π : Policy (Move (Fin 2) (Fin 2)) 1}
    (hπ : π ≠ addReturnSquarePolicy) : planHabit.weight π = 0 := by
  simp [planHabit, hπ]

noncomputable def x :
    Trial (SituatedBuildState Bool (Fin 2) (Fin 2) Bool)
      (SituatedOpenOutcome Bool (Fin 2) (Fin 2)) (Move (Fin 2) (Fin 2)) 1 :=
  situatedOpenBuildTrial Readers.situatedReadersFixture
    EndPrediction.uniformFixture ∅
    SituatedFixtureSettlesUpper.hiddenMass
    SituatedFixtureSettlesUpper.hiddenMass_nonneg
    SituatedFixtureSettlesUpper.hiddenMass_sum
    (Preference.constant (fun _ => 1) (fun _ => by norm_num))
    planHabit ⟨1, by norm_num⟩ (by norm_num)

noncomputable def K :
    SituatedBuildState Bool (Fin 2) (Fin 2) Bool → Finset Bool → ℝ :=
  (situatedJoin (X := Bool) (1 / 10) (by norm_num)).kernel x.gen.model.A

theorem hK (s : SituatedBuildState Bool (Fin 2) (Fin 2) Bool)
    (ω : Finset Bool) : 0 ≤ K s ω :=
  (softEndKernel_pos (by norm_num : (0 : ℝ) < 1 / 10) s ω).le

theorem belief_zero_exists (ξ : ℕ → Finset Bool → ℝ) :
    ∃ b, x.softBeliefUnder K hK ξ addReturnSquarePolicy 0 = some b := by
  apply Option.isSome_iff_exists.mp
  apply x.softBeliefUnder_isSome_of_pos K hK ξ
  intro s ω
  exact softEndKernel_pos (by norm_num : (0 : ℝ) < 1 / 10) s ω

theorem freeEnergy_zero_ne_top (ξ : ℕ → Finset Bool → ℝ) :
    x.softFreeEnergy K hK ξ addReturnSquarePolicy 0 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := belief_zero_exists ξ
  exact x.softFreeEnergy_ne_top_of_some K hK ξ addReturnSquarePolicy 0 hb

theorem freeEnergy_zero_ne_bot (ξ : ℕ → Finset Bool → ℝ) :
    x.softFreeEnergy K hK ξ addReturnSquarePolicy 0 ≠ ⊥ :=
  x.softFreeEnergy_ne_bot K hK ξ addReturnSquarePolicy 0

theorem g_zero_ne_top (ξ : ℕ → Finset Bool → ℝ) :
    x.gFrom (x.softBeliefUnder K hK ξ) addReturnSquarePolicy 0 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := belief_zero_exists ξ
  unfold Trial.gFrom
  rw [hb]
  simp only [show 0 < (1 : ℕ) by norm_num, dif_pos]
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  apply EReal.add_ne_top
  · unfold DarkTower.AIF.expectedFreeEnergy PolicyHorizon.horizonEFE
    refine Finset.sum_induction _ (· ≠ ⊤)
      (fun _ _ h₁ h₂ => EReal.add_ne_top h₁ h₂) (by simp) fun τ _ => ?_
    unfold PolicyHorizon.stepTerm
    apply EReal.add_ne_top
    · unfold PolicyHorizon.stepRisk
      rw [if_neg]
      · exact EReal.coe_ne_top _
      · rintro ⟨o, _, ho⟩
        norm_num [x, situatedOpenBuildTrial, Preference.shift,
          Preference.constant] at ho
    · exact EReal.coe_ne_top _
  · exact EReal.coe_ne_top _

theorem g_zero_ne_bot (ξ : ℕ → Finset Bool → ℝ) :
    x.gFrom (x.softBeliefUnder K hK ξ) addReturnSquarePolicy 0 ≠ ⊥ :=
  x.gFrom_ne_bot (x.softBeliefUnder K hK ξ) addReturnSquarePolicy 0

/-- A soft step-zero plan turn exists for every admissible input stream. -/
theorem turn_exists (ξ : ℕ → Finset Bool → ℝ) :
    ∃ r : TurnOutput (Move (Fin 2) (Fin 2)),
      x.SoftYields K hK ξ 0 (by norm_num) r := by
  apply x.exists_softYields K hK ξ 0 (by norm_num)
  · intro π
    exact x.softFreeEnergy_ne_bot K hK ξ π 0
  · exact ⟨addReturnSquarePolicy, planHabit_policy_pos,
      freeEnergy_zero_ne_top ξ, g_zero_ne_top ξ⟩

/-- Every yielded turn takes the fixture's sole supported move. -/
theorem turn_action (ξ : ℕ → Finset Bool → ℝ)
    (r : TurnOutput (Move (Fin 2) (Fin 2)))
    (hr : x.SoftYields K hK ξ 0 (by norm_num) r) :
    r.action = .addSquare 1 := by
  let bel := x.softBeliefUnder K hK ξ
  let F := x.softFreeEnergy K hK ξ
  have hsum : ∑ π, (x.posteriorFrom bel F r.temperature 0 π).toReal = 1 := by
    apply PrecisionExists.sum_toReal_posterior
    · exact fun π => x.softFreeEnergy_ne_bot K hK ξ π 0
    · exact fun π => x.gFrom_ne_bot bel π 0
    · refine ⟨addReturnSquarePolicy, ?_⟩
      apply (PrecisionExists.weightOf_ne_zero_iff _ _ _).2
      exact ⟨ne_of_gt planHabit_policy_pos, freeEnergy_zero_ne_top ξ,
        g_zero_ne_top ξ⟩
  have hoff (π : Policy (Move (Fin 2) (Fin 2)) 1)
      (hπ : π ≠ addReturnSquarePolicy) :
      x.posteriorFrom bel F r.temperature 0 π = 0 :=
    x.posteriorFrom_eq_zero_of_habit_zero bel F r.temperature 0 π
      (planHabit_other_zero hπ)
  have htargetReal :
      (x.posteriorFrom bel F r.temperature 0 addReturnSquarePolicy).toReal = 1 := by
    rw [← hsum]
    symm
    apply Finset.sum_eq_single addReturnSquarePolicy
    · intro π _ hπ
      rw [hoff π hπ]
      rfl
    · simp
  have htarget : 0 < x.posteriorFrom bel F r.temperature 0 addReturnSquarePolicy := by
    by_contra hn
    have hz : x.posteriorFrom bel F r.temperature 0 addReturnSquarePolicy = 0 :=
      le_antisymm (not_lt.mp hn) zero_le
    rw [hz] at htargetReal
    norm_num at htargetReal
  apply x.selectsFrom_eq_of_unique_support bel F r.temperature 0 (by norm_num)
    (.addSquare 1) r.action
  · intro π hπ
    change 0 < planHabit.weight π at hπ
    have : π = addReturnSquarePolicy := by
      by_contra hne
      rw [planHabit_other_zero hne] at hπ
      exact (lt_irrefl 0 hπ).elim
    subst π
    rfl
  · rw [SituatedReturnDominance.actionMassFrom_zero_eq_posterior]
    have heq : (fun _ : Fin 1 => Move.addSquare 1) = addReturnSquarePolicy := rfl
    rw [heq]
    exact htarget
  · exact hr.2

#print axioms planHabit_policy_pos
#print axioms planHabit_other_zero
#print axioms freeEnergy_zero_ne_top
#print axioms freeEnergy_zero_ne_bot
#print axioms g_zero_ne_top
#print axioms g_zero_ne_bot
#print axioms turn_exists
#print axioms turn_action

end DarkTower.WarMachine.SituatedReturnPlanFixture
