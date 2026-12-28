import DarkTower.AIF.LevelRecordOfRun
import DarkTower.AIF.PrecisionExists
import DarkTower.WarMachine.SituatedBuildRunModel

/-!
# The situated fixture's upper trial settles at step zero

The positive situated join kernel ensures that an arbitrary soft-input vector
cannot rule out the plan-level prior.  With the fixture's uniform build habit
and constant positive preference, one surviving policy therefore has finite
`F` and `G`, so the precision equation has a solution at step zero.
-/

namespace DarkTower.WarMachine.SituatedFixtureSettlesUpper

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision
open DarkTower.WarMachine.CascadeBuild

noncomputable local instance :
    DecidableEq (SituatedBuildState Bool (Fin 2) (Fin 2) Bool) :=
  Classical.decEq _

noncomputable def hiddenMass : Hidden (Fin 2) Bool → ℝ := fun _ => 1 / 8

theorem hiddenMass_nonneg (h : Hidden (Fin 2) Bool) : 0 ≤ hiddenMass h := by
  norm_num [hiddenMass]

theorem hiddenMass_sum : ∑ h, hiddenMass h = 1 := by
  simp [hiddenMass, Fintype.card_prod]

noncomputable def x :
    Trial (SituatedBuildState Bool (Fin 2) (Fin 2) Bool)
      (SituatedOpenOutcome Bool (Fin 2) (Fin 2)) (Move (Fin 2) (Fin 2)) 1 :=
  situatedOpenBuildTrial Readers.situatedReadersFixture
    EndPrediction.uniformFixture ∅ hiddenMass hiddenMass_nonneg hiddenMass_sum
    (Preference.constant (fun _ => 1) (fun _ => by norm_num))
    (Habit.uniform _) ⟨1, by norm_num⟩ (by norm_num)

noncomputable def K :
    SituatedBuildState Bool (Fin 2) (Fin 2) Bool → Finset Bool → ℝ :=
  (situatedJoin (X := Bool) (1 / 10) (by norm_num)).kernel x.gen.model.A

theorem hK (s : SituatedBuildState Bool (Fin 2) (Fin 2) Bool)
    (ω : Finset Bool) : 0 ≤ K s ω :=
  (softEndKernel_pos (by norm_num : (0 : ℝ) < 1 / 10) s ω).le

def policy : Policy (Move (Fin 2) (Fin 2)) 1 := fun _ => .handOver

theorem policy_habit_pos : 0 < x.gen.E.weight policy := by
  norm_num [x, situatedOpenBuildTrial, Habit.uniform]

theorem belief_zero_exists (ξ : ℕ → Finset Bool → ℝ) :
    ∃ b, x.softBeliefUnder K hK ξ policy 0 = some b := by
  apply Option.isSome_iff_exists.mp
  apply x.softBeliefUnder_isSome_of_pos K hK ξ
  intro s ω
  exact softEndKernel_pos (by norm_num : (0 : ℝ) < 1 / 10) s ω

theorem freeEnergy_zero_ne_top (ξ : ℕ → Finset Bool → ℝ) :
    x.softFreeEnergy K hK ξ policy 0 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := belief_zero_exists ξ
  exact x.softFreeEnergy_ne_top_of_some K hK ξ policy 0 hb

theorem g_zero_ne_top (ξ : ℕ → Finset Bool → ℝ) :
    x.gFrom (x.softBeliefUnder K hK ξ) policy 0 ≠ ⊤ := by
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

/-- For every soft-input stream, the explicit situated plan trial has a
settled precision at step zero. -/
theorem settledZero_exists (ξ : ℕ → Finset Bool → ℝ) :
    ∃ β, x.SettledFrom (x.softBeliefUnder K hK ξ)
      (x.softFreeEnergy K hK ξ) β 0 := by
  apply x.exists_settledFrom (x.softBeliefUnder K hK ξ)
    (x.softFreeEnergy K hK ξ) 0
    (fun π => x.softFreeEnergy_ne_bot K hK ξ π 0)
  exact ⟨policy, policy_habit_pos, freeEnergy_zero_ne_top ξ, g_zero_ne_top ξ⟩

noncomputable def settledZero (ξ : ℕ → Finset Bool → ℝ) : PolicyTemperature :=
  Classical.choose (settledZero_exists ξ)

theorem settledZero_spec (ξ : ℕ → Finset Bool → ℝ) :
    x.SettledFrom (x.softBeliefUnder K hK ξ)
      (x.softFreeEnergy K hK ξ) (settledZero ξ) 0 :=
  Classical.choose_spec (settledZero_exists ξ)

#print axioms settledZero_exists
#print axioms settledZero_spec

end DarkTower.WarMachine.SituatedFixtureSettlesUpper
