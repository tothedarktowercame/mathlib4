import DarkTower.WarMachine.SituatedEvidenceSensitivity
import DarkTower.AIF.SoftTurnRecord

namespace DarkTower.WarMachine

open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.PolicyPrecision
open DarkTower.AIF.PolicyRollout

noncomputable section

local instance {V I J X : Type} : DecidableEq (SituatedBuildState V I J X) :=
  Classical.decEq _

/-- The five projections use the same end message stream and the same trial. -/
def PlanScores {V I J X : Type} {T : ℕ}
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    (x : Trial (SituatedBuildState V I J X) (SituatedOpenOutcome V I J) (Move I J) T)
    (leak : ℝ) (hl : 0 < leak) (ξ : ℕ → Finset V → ℝ)
    (t : ℕ) (β : PolicyTemperature) :
    (Policy (Move I J) T → Option (Belief (SituatedBuildState V I J X))) ×
    (Policy (Move I J) T → EReal) × (Policy (Move I J) T → EReal) ×
    (Policy (Move I J) T → ENNReal) × Prop :=
  let hk := fun (s : SituatedBuildState V I J X) ω => (softEndKernel_pos hl s ω).le
  let bel := x.softBeliefUnder (softEndKernel leak) hk ξ
  let F := x.softFreeEnergy (softEndKernel leak) hk ξ
  (fun π => bel π t, fun π => F π t, fun π => x.gFrom bel π t,
    x.posteriorFrom bel F β t, x.SettledFrom bel F β t)

namespace SituatedPlanScores

open SituatedFixtureSettlesUpper SituatedEvidenceSensitivity

abbrev S := SituatedBuildState Bool (Fin 2) (Fin 2) Bool
abbrev P := Policy (Move (Fin 2) (Fin 2)) 1

def scores (ω : Finset Bool) (β : PolicyTemperature) :=
  PlanScores x (1 / 10) (by norm_num) (pointMessage ω) 0 β

theorem supported (π : P) : 0 < x.gen.E.weight π := by
  change (0 : ℝ) < 1
  norm_num

theorem belief (ω : Finset Bool) (β : PolicyTemperature) (π : P) :
    ∃ b, (scores ω β).1 π = some b ∧
      ∀ target, (∑ s, if s.finish = target then b.p s else 0) =
        if target = ω then 10 / 13 else 1 / 13 := by
  obtain ⟨b, hb⟩ := belief_zero_exists (pointMessage ω)
  have he : x.softBeliefUnder K hK (pointMessage ω) π 0 = some b := hb
  exact ⟨b, he, fun target => pointMessage_belief_finish_mass ω target π he⟩

theorem freeEnergy (ω : Finset Bool) (β : PolicyTemperature) (π : P) :
    (scores ω β).2.1 π = ↑(-Real.log (13 / 40)) := by
  obtain ⟨b, hb⟩ := belief_zero_exists (pointMessage ω)
  change x.softStepFreeEnergy K hK (pointMessage ω) π 0 = _
  rw [x.softStepFreeEnergy_zero K hK (pointMessage ω) π (s' := b) hb,
    predictedState_noTransition, initialBeliefAsBelief_p]
  exact congrArg (fun z : ℝ => (↑(-Real.log z) : EReal)) (pointMessage_evidence ω)

/-- At horizon one there is a single risk-plus-ambiguity term and zero novelty. -/
theorem expected (ω : Finset Bool) (β : PolicyTemperature) (π : P) {b : Belief S}
    (hb : (scores ω β).1 π = some b) :
    (scores ω β).2.2.1 π =
      PolicyHorizon.stepTerm (planningModel x.gen.model b) (policySeq Nat.one_pos π) 1
        (fun _ _ => 1) := by
  change x.gFrom (x.softBeliefUnder K hK (pointMessage ω)) π 0 = _
  change x.softBeliefUnder K hK (pointMessage ω) π 0 = some b at hb
  unfold Trial.gFrom
  rw [hb]
  simp only [Nat.one_pos, dif_pos, Nat.sub_zero]
  have hn : x.noveltyFrom b π 0 Nat.one_pos = 0 := by
    have hz : ∀ o s, x.novelty o s = 0 := fun _ _ => rfl
    simp [Trial.noveltyFrom, Trial.noveltyStep, hz]
  rw [hn, EReal.coe_zero, sub_zero]
  unfold expectedFreeEnergy PolicyHorizon.horizonEFE
  rw [Fintype.sum_unique]
  rfl

theorem finite_G (ω : Finset Bool) (β : PolicyTemperature) (π : P) :
    (scores ω β).2.2.1 π ≠ ⊤ := by
  obtain ⟨b, hb, _⟩ := belief ω β π
  rw [expected ω β π hb]
  unfold PolicyHorizon.stepTerm PolicyHorizon.stepRisk
  rw [if_neg]
  · exact EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  · rintro ⟨o, _, ho⟩
    norm_num at ho

theorem posterior (ω : Finset Bool) (β : PolicyTemperature) (π : P) :
    (scores ω β).2.2.2.1 π =
      extendedPolicyPosterior β x.gen.E (fun _ => 0) (scores ω β).2.2.1 π := by
  change extendedPolicyPosterior β x.gen.E (scores ω β).2.1 (scores ω β).2.2.1 π = _
  rw [show (scores ω β).2.1 = fun _ => ↑(-Real.log (13 / 40)) from funext (freeEnergy ω β)]
  exact extendedPolicyPosterior_const _ _ _ _ _

theorem settled (ω : Finset Bool) (β : PolicyTemperature) :
    (scores ω β).2.2.2.2 ↔ β.beta = 1 := by
  change x.precisionErrorFrom (x.softBeliefUnder K hK (pointMessage ω))
    (x.softFreeEnergy K hK (pointMessage ω)) β 0 = 0 ↔ _
  have he (π : P) : x.posteriorFrom (x.softBeliefUnder K hK (pointMessage ω))
      (x.softFreeEnergy K hK (pointMessage ω)) β 0 π =
      x.priorFrom (x.softBeliefUnder K hK (pointMessage ω)) β 0 π := posterior ω β π
  unfold Trial.precisionErrorFrom
  simp only [he, sub_self, zero_mul, Finset.sum_const_zero, add_zero, sub_eq_zero]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem posterior_weights (ω : Finset Bool) (β : PolicyTemperature) (π : P) :
    (scores ω β).2.2.2.1 π =
      EReal.exp (-((policyPrecision β : EReal) * (scores ω β).2.2.1 π)) /
        ∑ ρ, EReal.exp (-((policyPrecision β : EReal) * (scores ω β).2.2.1 ρ)) := by
  have hw (ρ : P) : x.gen.E.weight ρ = 1 := rfl
  rw [posterior]
  simp only [extendedPolicyPosterior, extendedPolicyWeight, hw, ENNReal.ofReal_one, one_mul, sub_zero]

theorem settled_temperature (ω : Finset Bool) : (settledZero (pointMessage ω)).beta = 1 :=
  (settled ω _).mp (settledZero_spec (pointMessage ω))

theorem settled_instance (ω : Finset Bool) : (scores ω (settledZero (pointMessage ω))).2.2.2.2 :=
  settledZero_spec (pointMessage ω)

/-- Every move transfers the same finish marginal to the next start. -/
theorem nextStart (ω : Finset Bool) (β : PolicyTemperature) (π : P) {b : Belief S}
    (hb : (scores ω β).1 π = some b) (target : Finset Bool) :
    (∑ s, if s.start = target then rolloutState (planningModel x.gen.model b)
      (policySeq Nat.one_pos π) 1 s else 0) = if target = ω then 10 / 13 else 1 / 13 := by
  exact (transition_start_marginal (policySeq Nat.one_pos π 0) b.p target).trans
    (pointMessage_belief_finish_mass ω target π hb)

theorem sameStart (ω : Finset Bool) (β : PolicyTemperature) (π ρ : P)
    {b c : Belief S} (hb : (scores ω β).1 π = some b) (hc : (scores ω β).1 ρ = some c)
    (target : Finset Bool) :
    (∑ s, if s.start = target then rolloutState (planningModel x.gen.model b)
      (policySeq Nat.one_pos π) 1 s else 0) =
    (∑ s, if s.start = target then rolloutState (planningModel x.gen.model c)
      (policySeq Nat.one_pos ρ) 1 s else 0) :=
  (nextStart ω β π hb target).trans (nextStart ω β ρ hc target).symm

end SituatedPlanScores
end
end DarkTower.WarMachine
