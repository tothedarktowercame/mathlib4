import DarkTower.WarMachine.SelectionMissionChoice

namespace DarkTower.WarMachine.SelectionLumped
open SelectionGOverCascades SelectionToken
open SelectionR1
open SelectionBenefitScore (pat benefitScore benefitCandidate outcome predict)
open SelectionGOverChains CTauClassPreference
open CascadeEFE CascadeCoApplyG CascadeCoApplyGNovelty Proof2.ContainmentOrder
open Proof2.CoApplicationKernel Holes DarkTower.AIF PolicyPrecision
open scoped Classical
noncomputable section

/-- The probability of useful unattended work. A caller with no reading
supplies certainty, which is the original one-step forecast. -/
abbrev Chance := Set.Icc (0:ℝ) 1
def certainChance : Chance := ⟨1,zero_le_one,le_rfl⟩
abbrev Key := Option (ℝ × EndingClass × Bool × ℕ)
def firing (p : SelectionPolicy) (s : Finset SelectionToken) :=
  Finset.univ.filter fun i => CascadeTransition.guard (pat p i) s
def shape (p : SelectionPolicy) (s : Finset SelectionToken) (e : EndingClass) (q : ℝ) : Key :=
  let f := firing p s
  some (q,e,decide (canBegin ∈ s ∪ f.biUnion (fun i => (pat p i).produces)),f.card)
def predictMass (q : ℝ) (e : EndingClass) (b : Bool) (d : EndingClass) :=
  if b then (if e = d then q else 0) + (if .unrelated = d then 1-q else 0)
  else if .notYetEvaluated = d then (1:ℝ) else 0
def assess (C : Fin 1 → ProbabilityKernel Unit EndingClass) :
    Option ((EndingClass → ℝ) × ℝ) → SelectionMissionChoice.Score
  | none => none
  | some (P,nov) =>
    if ∀ d, P d ≠ 0 → 0 < (C 0).mass () d then
      some (.ok ((∑ d, klTerm (P d) ((C 0).mass () d)) - nov))
    else some (.error .inadmissibleRisk)

end
end DarkTower.WarMachine.SelectionLumped

namespace DarkTower.WarMachine.SelectionFeasibility
open CTauClassPreference CascadeEFE SelectionLumped
noncomputable section

def mix (p : ℝ) (law : EndingClass → ℝ) (d : EndingClass) :=
  p * law d + (if d = .stopTheLine then 1-p else 0)

def forecast (p q : ℝ) (e : EndingClass) (b : Bool) :=
  mix p (predictMass q e b)

theorem blocked (p q : ℝ) (e : EndingClass) :
    forecast p q e false = fun d =>
      if d = .notYetEvaluated then p else if d = .stopTheLine then 1-p else 0 := by
  funext d
  cases d <;> simp [forecast,mix,predictMass]

theorem certain (q : ℝ) (e : EndingClass) (b : Bool) :
    forecast 1 q e b = predictMass q e b := by
  funext d
  simp [forecast,mix]

theorem forecastOne (p q : ℝ) (e : EndingClass) (b : Bool) :
    ∑ d, forecast p q e b d = 1 := by
  cases b <;> simp [forecast,mix,predictMass,Finset.sum_add_distrib,← Finset.mul_sum]

theorem forecastNonneg {p q : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (e : EndingClass) (b : Bool) (d : EndingClass) : 0 ≤ forecast p q e b d := by
  have a : 0 ≤ predictMass q e b d := by
    unfold predictMass
    split_ifs <;> linarith [hq.1,hq.2]
  exact add_nonneg (mul_nonneg hp.1 a) (ite_nonneg (sub_nonneg.mpr hp.2) le_rfl)

end
end DarkTower.WarMachine.SelectionFeasibility

namespace DarkTower.WarMachine.SelectionLumped
open SelectionGOverCascades SelectionToken SelectionR1
open SelectionBenefitScore (pat benefitScore benefitCandidate outcome predict)
open SelectionGOverChains CTauClassPreference
open CascadeEFE CascadeCoApplyG CascadeCoApplyGNovelty Proof2.ContainmentOrder
open Proof2.CoApplicationKernel Holes DarkTower.AIF PolicyPrecision
open scoped Classical
noncomputable section

def termsOf (k : Key) (p : ℝ := 1) :=
  k.map fun (q,e,b,n) => (SelectionFeasibility.forecast p q e b, n * (1/4:ℝ))
def evaluate (C : Fin 1 → ProbabilityKernel Unit EndingClass) (k : Key) (p : ℝ := 1) :=
  assess C (termsOf k p)

theorem forecastTerms (p : SelectionPolicy) (s : Finset SelectionToken) (hb : benefitBelow ∉ s)
    (e : EndingClass) (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (r : ℝ) :
    let c := benefitCandidate p s q lo hi e
    termsOf (shape p s e q) r =
      some (SelectionFeasibility.mix r
        ((push (prediction c.initial (coKernel (pat p)) 1) c.observation).mass ()),
        expectedNovelty (pat p) c.counts c.initial 0) := by
  have no (i j) : ¬ containmentOrder (pat p) i j := by
    intro h
    have dis (x y : SelectionPattern) : ¬ ((interpret x).produces ∩ (interpret y).consumes).Nonempty := by
      cases x <;> cases y <;> decide
    exact dis _ _ h.2
  have ac : acyclicDescent (containmentOrder (pat p)) :=
    fun i => not_reach_of_none i (no i) i
  have fr : enabledFrontier (pat p) (containmentOrder (pat p)) s = firing p s := by
    ext i
    simp [enabledFrontier,firing,show ∀ j, ¬ Reach (containmentOrder (pat p)) i j from
      fun j => not_reach_of_none i (no i) j]
  let c := benefitCandidate p s q lo hi e
  let P := push (prediction c.initial (coKernel (pat p)) 1) c.observation
  let b := decide (canBegin ∈ coStep (pat p) s)
  have law (d) : P.mass () d = predictMass q e b d := by
    change outcome p s q lo hi e d = _
    rw [outcome,predict]
    have hn : benefitBelow ∉ coStep (pat p) s := by
      simp [coStep,hb,pat]
      exact fun i _ => (benefitBelow_inert _).2.2
    simp only [predEnding, initialR1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : canBegin ∈ coStep (pat p) s <;>
      simp [observedClassR1,predictMass,b,h,hn,show canBegin ≠ benefitBelow by decide]
    all_goals split_ifs <;> ring
  have nov : expectedNovelty (pat p) c.counts c.initial 0 = (firing p s).card * (1/4:ℝ) := by
    simp only [expectedNovelty,prediction,c,benefitCandidate,finiteKernel,initialR1,add_mul,
      Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [SelectionBenefitScore.frontier,fr]
    simp [novelty_11]; ring
  have eb : decide (canBegin ∈ s ∪ (firing p s).biUnion (fun i => (pat p i).produces)) = b := by
    simp [b,coStep,fr]
  simp only [termsOf,shape,Option.map_some,eb,SelectionFeasibility.forecast]
  rw [show expectedNovelty (pat p) (benefitCandidate p s q lo hi e).counts (benefitCandidate p s q lo hi e).initial 0 = _ from nov]
  exact congrArg (fun x => some (SelectionFeasibility.mix r x, (firing p s).card * (1/4:ℝ))) (funext law).symm

theorem formula (p : SelectionPolicy) (s : Finset SelectionToken) (hb : benefitBelow ∉ s)
    (e : EndingClass) (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (C : Fin 1 → ProbabilityKernel Unit EndingClass) :
    some (benefitScore p s q lo hi e 1 C) = evaluate C (shape p s e q) := by
  have no (i j) : ¬ containmentOrder (pat p) i j := by
    intro h
    have dis (x y : SelectionPattern) : ¬ ((interpret x).produces ∩ (interpret y).consumes).Nonempty := by
      cases x <;> cases y <;> decide
    exact dis _ _ h.2
  have ac : acyclicDescent (containmentOrder (pat p)) :=
    fun i => not_reach_of_none i (no i) i
  let c := benefitCandidate p s q lo hi e
  let P := push (prediction c.initial (coKernel (pat p)) 1) c.observation
  have amb (a : ProbabilityKernel Unit (Finset SelectionToken)) : CascadeEFE.ambiguity a c.observation = 0 := by
    have hz (t) : CascadeEFE.entropy (c.observation.mass t) = 0 := by
      unfold CascadeEFE.entropy; rw [Finset.sum_eq_zero,neg_zero]
      exact fun d _ => by simp only [c,benefitCandidate,finiteKernel]; split <;> simp
    simp [CascadeEFE.ambiguity,hz]
  have adm : (∀ t : Fin 1, PreferenceRiskSeparation.riskAdmissible
      (push (prediction c.initial (coKernel (pat p)) (t.val+1)) c.observation) (C t)) ↔
      ∀ d, P.mass () d ≠ 0 → 0 < (C 0).mass () d := by
    rw [Fin.forall_fin_one]
    change PreferenceRiskSeparation.riskAdmissible P (C 0) ↔ _
    simp [PreferenceRiskSeparation.riskAdmissible,show P.support () = Finset.univ.toList from rfl]
    exact ⟨fun h => h (),fun h u => by cases u; exact h⟩
  change some (scoreCascadeCoN c 1 C) = _
  rw [evaluate,forecastTerms _ _ hb _ _ lo hi]
  simp only [scoreCascadeCoN,scoreCascadeCo,show c.patterns = some (pat p) from rfl,
    dif_pos ac,scoreWithKernel,assess,show ∀ x, SelectionFeasibility.mix 1 x = x by
      intro x; funext d; simp [SelectionFeasibility.mix]]
  by_cases h : ∀ d, P.mass () d ≠ 0 → 0 < (C 0).mass () d
  · rw [dif_pos (adm.mpr h),if_pos h]
    simp only [totalG,totalNovelty,Fin.sum_univ_one,Fin.val_zero,zero_add,stepG,CascadeEFE.risk,amb,add_zero]
    rfl
  · rw [dif_neg (mt adm.mp h),if_neg h]

end
end DarkTower.WarMachine.SelectionLumped
