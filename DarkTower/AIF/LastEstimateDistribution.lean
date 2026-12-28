import DarkTower.AIF.SoftTrialRecordOfRun
import DarkTower.AIF.StoppedReading
import DarkTower.WarMachine.SituatedBuildRunExists

/-!
# The stopped last-state estimate is normalized

The last-state estimate is a posterior-weighted mixture of smoothed state
beliefs.  It therefore sums to one when the policy posterior is normalized
and every policy with positive posterior mass still has a belief.
-/

namespace DarkTower.AIF

open PolicyPrecision

universe u

namespace Trial.StoppedReading

variable {S O U Ω : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U] [Fintype Ω]
  {T : ℕ} {x : Trial S O U T} {K : S → Ω → ℝ}
  {hK : ∀ s ω, 0 ≤ K s ω} {ξ : ℕ → Ω → ℝ}
  {sel : ℕ → ℕ} {test : (S → ℝ) → Prop}

/-- A normalized posterior mixture of surviving smoothed beliefs is a
normalized last-state estimate. -/
theorem sum_lastEstimate_of_posterior_normalized
    (r : x.StoppedReading K hK ξ sel test)
    (hpost : ∑ π, (x.posteriorFrom (x.softBeliefUnder K hK ξ)
      (x.softFreeEnergy K hK ξ) r.stopTemperature r.stop π).toReal = 1)
    (hbel : ∀ π, 0 < (x.posteriorFrom (x.softBeliefUnder K hK ξ)
      (x.softFreeEnergy K hK ξ) r.stopTemperature r.stop π).toReal →
      ∃ b, x.softBeliefUnder K hK ξ π r.stop = some b) :
    ∑ s, r.lastEstimate s = 1 := by
  unfold lastEstimate Trial.softStateEstimateUpTo Trial.softPosteriorAt
  rw [Finset.sum_comm]
  calc
    _ = ∑ π, (x.posteriorFrom (x.softBeliefUnder K hK ξ)
          (x.softFreeEnergy K hK ξ) r.stopTemperature r.stop π).toReal := by
      apply Finset.sum_congr rfl
      intro π _
      by_cases hp : 0 < (x.posteriorFrom (x.softBeliefUnder K hK ξ)
          (x.softFreeEnergy K hK ξ) r.stopTemperature r.stop π).toReal
      · obtain ⟨b, hb⟩ := hbel π hp
        rw [← Finset.mul_sum,
          x.sum_softSmoothedMassUpTo_of_some K hK ξ r.stop π r.stop
            (le_refl _) hb, mul_one]
      · have hz : (x.posteriorFrom (x.softBeliefUnder K hK ξ)
            (x.softFreeEnergy K hK ξ) r.stopTemperature r.stop π).toReal = 0 :=
          le_antisymm (not_lt.mp hp) ENNReal.toReal_nonneg
        simp [hz]
    _ = 1 := hpost

#print axioms sum_lastEstimate_of_posterior_normalized

end Trial.StoppedReading

end DarkTower.AIF

namespace DarkTower.WarMachine.SituatedBuildRunExists

open DarkTower.AIF
open DarkTower.AIF.CascadeBuild
open DarkTower.AIF.PrecisionExists
open DarkTower.WarMachine.SituatedFixtureSettlesLower
open DarkTower.WarMachine.ActiveInferenceProfileDeepExample

private theorem actionHabit_pos : 0 < actionTrial.gen.E.weight emptyPolicy := by
  change 0 < ((situatedCascadeHabitLink squares (Habit.uniform _)).descend
    predicted predicted_nonneg).weight emptyPolicy
  rw [situatedCascadeHabitLink_positiveSupport]
  · obtain ⟨o, ho⟩ := exists_pos_of_sum_one predicted_nonneg predicted_sum
    exact ⟨o, ho, generatesUnits_empty squares o.1.1 o.1.2.squares⟩
  · intro π
    norm_num [Habit.uniform]

private theorem actionBelief_exists (π : Policy (Finset (Fin 2)) 1) :
    ∃ b, actionTrial.softBeliefUnder actionTrial.gen.model.A
      actionTrial.gen.model.A_nonneg (pointStream lowerObs) π 0 = some b := by
  apply Option.isSome_iff_exists.mp
  apply actionTrial.softBeliefUnder_isSome_of_pos
  intro s o
  change 0 < actionCounts.a.conc o s / ∑ o', actionCounts.a.conc o' s
  exact div_pos (actionCounts.a.pos o s)
    (Finset.sum_pos (fun o' _ => actionCounts.a.pos o' s) Finset.univ_nonempty)

private theorem actionF_ne_top :
    actionTrial.softFreeEnergy actionTrial.gen.model.A
      actionTrial.gen.model.A_nonneg (pointStream lowerObs) emptyPolicy 0 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := actionBelief_exists emptyPolicy
  exact actionTrial.softFreeEnergy_ne_top_of_some actionTrial.gen.model.A
    actionTrial.gen.model.A_nonneg (pointStream lowerObs) emptyPolicy 0 hb

private theorem actionG_ne_top :
    actionTrial.gFrom
      (actionTrial.softBeliefUnder actionTrial.gen.model.A
        actionTrial.gen.model.A_nonneg (pointStream lowerObs)) emptyPolicy 0 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := actionBelief_exists emptyPolicy
  unfold Trial.gFrom
  rw [hb]
  simp only [dif_pos (by norm_num : 0 < 1)]
  obtain ⟨g, hg⟩ := expectedFreeEnergy_coe_of_pos
    (planningModel actionTrial.gen.model b) (by norm_num)
    (restOfPolicy emptyPolicy 0) (actionTrial.gen.C.shift 0)
    (by
      intro τ o
      change 0 < actionCounts.c o / ∑ o', actionCounts.c o'
      exact div_pos (actionCounts.c_pos o)
        (Finset.sum_pos (fun o' _ => actionCounts.c_pos o') Finset.univ_nonempty))
  rw [hg, ← EReal.coe_sub]
  exact EReal.coe_ne_top _

private theorem actionPosterior_sum :
    ∑ π, (actionTrial.posteriorFrom
      (actionTrial.softBeliefUnder actionTrial.gen.model.A
        actionTrial.gen.model.A_nonneg (pointStream lowerObs))
      (actionTrial.softFreeEnergy actionTrial.gen.model.A
        actionTrial.gen.model.A_nonneg (pointStream lowerObs))
      actionRun.halt.stopTemperature actionRun.halt.stop π).toReal = 1 := by
  unfold Trial.posteriorFrom
  apply sum_toReal_posterior
  · intro π
    exact actionTrial.softFreeEnergy_ne_bot actionTrial.gen.model.A
      actionTrial.gen.model.A_nonneg (pointStream lowerObs) π actionRun.halt.stop
  · intro π
    exact actionTrial.gFrom_ne_bot _ π actionRun.halt.stop
  · refine ⟨emptyPolicy, (weightOf_ne_zero_iff _ _ _).2 ⟨?_, ?_, ?_⟩⟩
    · exact actionHabit_pos.ne'
    · simpa [actionRun_stop] using actionF_ne_top
    · simpa [actionRun_stop] using actionG_ne_top

private theorem actionPosterior_belief
    (π : Policy (Finset (Fin 2)) 1)
    (_ : 0 < (actionTrial.posteriorFrom
      (actionTrial.softBeliefUnder actionTrial.gen.model.A
        actionTrial.gen.model.A_nonneg (pointStream lowerObs))
      (actionTrial.softFreeEnergy actionTrial.gen.model.A
        actionTrial.gen.model.A_nonneg (pointStream lowerObs))
      actionRun.halt.stopTemperature actionRun.halt.stop π).toReal) :
    ∃ b, actionTrial.softBeliefUnder actionTrial.gen.model.A
      actionTrial.gen.model.A_nonneg (pointStream lowerObs) π actionRun.halt.stop = some b := by
  simpa [actionRun_stop] using actionBelief_exists π

/-- The concrete situated action run's passed-up last-state estimate is a
probability distribution, with no remaining premises. -/
theorem actionRun_lastEstimate_sum :
    ∑ s, actionRun.halt.lastEstimate s = 1 :=
  actionRun.halt.sum_lastEstimate_of_posterior_normalized
    actionPosterior_sum actionPosterior_belief

#print axioms actionRun_lastEstimate_sum

end DarkTower.WarMachine.SituatedBuildRunExists
