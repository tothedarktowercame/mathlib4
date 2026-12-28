import DarkTower.WarMachine.SituatedBuildRunExists

/-!
# Situated action settlement for arbitrary positive counts

The count structure already carries strict positivity of its likelihood,
transition, preference, initial-state and habit tables.  After the situated
join replaces the initial state and the cascade link replaces the habit,
those facts suffice to repeat the fixture's step-zero settlement proof for
learned as well as initial counts.
-/

namespace DarkTower.WarMachine.SituatedFixtureSettlesLowerGeneral

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PolicyPrecision
open DarkTower.WarMachine.ActiveInferenceProfileDeepExample

abbrev PlanOutcome := SituatedOpenOutcome Bool (Fin 2) (Fin 2)
abbrev ActionPolicy := Policy (Finset (Fin 2)) 1

/-- The handed-down action trial for arbitrary positive concentrations. -/
noncomputable def lowerTrial
    (c : Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1)
    (β₁ : PolicyTemperature) (hT₁ : 0 < 1)
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1) :=
  lowerTrialWithHandedHabit
    (situatedJoin (X := Bool) (1 / 10) (by norm_num))
    (situatedCascadeHabitLink squares (Habit.uniform _))
    c β₁ hT₁ P hP hsum

theorem emptyPolicy_habit_pos
    (c : Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1)
    (β₁ : PolicyTemperature) (hT₁ : 0 < 1)
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1) :
    0 < (lowerTrial c β₁ hT₁ P hP hsum).gen.E.weight
      SituatedFixtureSettlesLower.emptyPolicy := by
  change 0 < ((situatedCascadeHabitLink squares (Habit.uniform _)).descend
    P hP).weight SituatedFixtureSettlesLower.emptyPolicy
  rw [situatedCascadeHabitLink_positiveSupport]
  · obtain ⟨o, ho⟩ := exists_pos_of_sum_one hP hsum
    exact ⟨o, ho, generatesUnits_empty squares o.1.1 o.1.2.squares⟩
  · intro π
    norm_num [Habit.uniform]

theorem lowerTrial_A_pos
    (c : Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1)
    (β₁ : PolicyTemperature) (hT₁ : 0 < 1)
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (s : Finset Bool) (o : Fin 3) :
    0 < (lowerTrial c β₁ hT₁ P hP hsum).gen.model.A s o := by
  change 0 < c.a.conc o s / ∑ o', c.a.conc o' s
  exact div_pos (c.a.pos o s)
    (Finset.sum_pos (fun o' _ => c.a.pos o' s) Finset.univ_nonempty)

theorem lowerTrial_belief_zero_exists
    (c : Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1)
    (β₁ : PolicyTemperature) (hT₁ : 0 < 1)
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (obs : ℕ → Fin 3) (π : ActionPolicy) :
    ∃ b, (lowerTrial c β₁ hT₁ P hP hsum).softBeliefUnder
      (lowerTrial c β₁ hT₁ P hP hsum).gen.model.A
      (lowerTrial c β₁ hT₁ P hP hsum).gen.model.A_nonneg
      (pointStream obs) π 0 = some b := by
  apply Option.isSome_iff_exists.mp
  apply (lowerTrial c β₁ hT₁ P hP hsum).softBeliefUnder_isSome_of_pos
  exact lowerTrial_A_pos c β₁ hT₁ P hP hsum

theorem lowerTrial_C_pos
    (c : Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1)
    (β₁ : PolicyTemperature) (hT₁ : 0 < 1)
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (t : ℕ) (o : Fin 3) :
    0 < (lowerTrial c β₁ hT₁ P hP hsum).gen.C.mass t o := by
  change 0 < c.c o / ∑ o', c.c o'
  exact div_pos (c.c_pos o)
    (Finset.sum_pos (fun o' _ => c.c_pos o') Finset.univ_nonempty)

theorem lowerTrial_g_zero_ne_top
    (c : Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1)
    (β₁ : PolicyTemperature) (hT₁ : 0 < 1)
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (obs : ℕ → Fin 3) :
    (lowerTrial c β₁ hT₁ P hP hsum).gFrom
      ((lowerTrial c β₁ hT₁ P hP hsum).softBeliefUnder
        (lowerTrial c β₁ hT₁ P hP hsum).gen.model.A
        (lowerTrial c β₁ hT₁ P hP hsum).gen.model.A_nonneg
        (pointStream obs)) SituatedFixtureSettlesLower.emptyPolicy 0 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := lowerTrial_belief_zero_exists c β₁ hT₁ P hP hsum obs
    SituatedFixtureSettlesLower.emptyPolicy
  unfold Trial.gFrom
  rw [hb]
  simp only [dif_pos (by norm_num : 0 < 1)]
  obtain ⟨g, hg⟩ := SituatedFixtureSettlesLower.expectedFreeEnergy_coe_of_pos
    (planningModel (lowerTrial c β₁ hT₁ P hP hsum).gen.model b) (by norm_num)
    (restOfPolicy SituatedFixtureSettlesLower.emptyPolicy 0)
    ((lowerTrial c β₁ hT₁ P hP hsum).gen.C.shift 0)
    (by
      intro τ o
      simpa [Preference.shift] using
        lowerTrial_C_pos c β₁ hT₁ P hP hsum τ o)
  rw [hg, ← EReal.coe_sub]
  exact EReal.coe_ne_top _

/-- Every positive count table, normalized situated prediction and hard
observation stream admits a settled action temperature at step zero. -/
theorem lowerTrial_settled_zero_exists
    (c : Concentrations (Finset Bool) (Fin 3) (Finset (Fin 2)) 1)
    (β₁ : PolicyTemperature) (hT₁ : 0 < 1)
    (P : PlanOutcome → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1)
    (obs : ℕ → Fin 3) :
    ∃ β, (lowerTrial c β₁ hT₁ P hP hsum).SettledFrom
      ((lowerTrial c β₁ hT₁ P hP hsum).softBeliefUnder
        (lowerTrial c β₁ hT₁ P hP hsum).gen.model.A
        (lowerTrial c β₁ hT₁ P hP hsum).gen.model.A_nonneg
        (pointStream obs))
      ((lowerTrial c β₁ hT₁ P hP hsum).softFreeEnergy
        (lowerTrial c β₁ hT₁ P hP hsum).gen.model.A
        (lowerTrial c β₁ hT₁ P hP hsum).gen.model.A_nonneg
        (pointStream obs)) β 0 := by
  let x := lowerTrial c β₁ hT₁ P hP hsum
  apply x.exists_settledFrom
  · intro π
    exact x.softFreeEnergy_ne_bot x.gen.model.A x.gen.model.A_nonneg
      (pointStream obs) π 0
  · obtain ⟨b, hb⟩ := lowerTrial_belief_zero_exists c β₁ hT₁ P hP hsum
      obs SituatedFixtureSettlesLower.emptyPolicy
    exact ⟨SituatedFixtureSettlesLower.emptyPolicy,
      emptyPolicy_habit_pos c β₁ hT₁ P hP hsum,
      x.softFreeEnergy_ne_top_of_some x.gen.model.A x.gen.model.A_nonneg
        (pointStream obs) SituatedFixtureSettlesLower.emptyPolicy 0 hb,
      lowerTrial_g_zero_ne_top c β₁ hT₁ P hP hsum obs⟩

/-! ## Required learned-count acceptance instance -/

namespace Acceptance

open DarkTower.WarMachine.SituatedBuildRunExists

noncomputable def learnedCounts :=
  ActiveInferenceProfileDeepExample.actionCounts.learnFromStoppedReading
    0 (by norm_num) actionRun

theorem learnedCounts_settled_zero_exists :
    ∃ β, (lowerTrial learnedCounts ⟨1, by norm_num⟩ (by norm_num)
        predicted predicted_nonneg predicted_sum).SettledFrom
      ((lowerTrial learnedCounts ⟨1, by norm_num⟩ (by norm_num)
        predicted predicted_nonneg predicted_sum).softBeliefUnder
        (lowerTrial learnedCounts ⟨1, by norm_num⟩ (by norm_num)
          predicted predicted_nonneg predicted_sum).gen.model.A
        (lowerTrial learnedCounts ⟨1, by norm_num⟩ (by norm_num)
          predicted predicted_nonneg predicted_sum).gen.model.A_nonneg
        (pointStream lowerObs))
      ((lowerTrial learnedCounts ⟨1, by norm_num⟩ (by norm_num)
        predicted predicted_nonneg predicted_sum).softFreeEnergy
        (lowerTrial learnedCounts ⟨1, by norm_num⟩ (by norm_num)
          predicted predicted_nonneg predicted_sum).gen.model.A
        (lowerTrial learnedCounts ⟨1, by norm_num⟩ (by norm_num)
          predicted predicted_nonneg predicted_sum).gen.model.A_nonneg
        (pointStream lowerObs)) β 0 :=
  lowerTrial_settled_zero_exists learnedCounts ⟨1, by norm_num⟩ (by norm_num)
    predicted predicted_nonneg predicted_sum lowerObs

end Acceptance

end DarkTower.WarMachine.SituatedFixtureSettlesLowerGeneral
