import DarkTower.WarMachine.SelectionForecast

/-!
One supplied cascade makes one pick from a field. That pick supplies the benefit
link, starting tokens and ending class for its score. A missing named reading
refuses the score while retaining the pick. This file leaves menu construction,
rank, the trial over the menu, ties, the budget and the explanation record open.
-/

namespace DarkTower.WarMachine.SelectionCascadeScores
open SelectionGOverCascades SelectionToken SelectionR1 SelectionBenefitScore R1ThreeAxes
open CTauClassPreference CascadeEFE CascadeCoApplyG CascadeCoApplyGNovelty
open SelectionGOverChains Holes Proof2.ContainmentOrder Proof2.CoApplicationKernel
open SelectionMissionScore PatternThetaNovelty
open R20Step (Target cascadePick)
noncomputable section

variable {B : Type} (p : SelectionPolicy) (field : List R20Step.Candidate)
  (facts : Target → SelectionFacts) (link : Target → Option B)
  (reading : B → Option (Belief BenefitState)) (focus : Target)
  (rel : Target → Target → R20Step.TargetRelation) (H : ℕ)
  (C : Fin H → ProbabilityKernel Unit EndingClass)
open SelectionLumped (Chance certainChance)

def rate (p : Target → Chance) (t : Option Target) := t.elim certainChance p

/-- At one step the forecast of the pick is the full law used for scoring.
Longer rollouts retain their existing benefit model. No pick has no mission
to which a feasibility reading could apply. -/
def scorePolicy (feasible : Target → Chance := fun _ => certainChance) :
    Option Target × SelectionMissionChoice.Score :=
  let chosen := cascadePick p.steps (fun t => (facts t).giraffe) field
  let target := chosen.map (·.target)
  let base := target.elim ∅ (fun t => initialTokens (facts t))
  let ending := pickEnding focus rel chosen
  let assessPick := fun (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) =>
    if h : H = 1 then
      SelectionLumped.evaluate (h ▸ C) (SelectionLumped.shape p base ending q) (rate feasible target).val
    else some (benefitScore p base q lo hi ending H C)
  (target, match target.bind link with
    | none => assessPick 1 zero_le_one le_rfl
    | some b => (reading b).bind fun r =>
        assessPick (belowMass r) (belowMass_mem r).1 (belowMass_mem r).2)

theorem certainPolicy (feasible : Target → Chance)
    (h : ∀ t, (cascadePick p.steps (fun t => (facts t).giraffe) field).map (·.target) = some t →
      feasible t = certainChance) :
    scorePolicy p field facts link reading focus rel H C feasible =
      let chosen := cascadePick p.steps (fun t => (facts t).giraffe) field
      let target := chosen.map (·.target)
      let base := target.elim ∅ (fun t => initialTokens (facts t))
      let ending := pickEnding focus rel chosen
      (target, match target.bind link with
        | none => some (benefitScore p base 1 zero_le_one le_rfl ending H C)
        | some b => (reading b).map fun r =>
            benefitScore p base (belowMass r) (belowMass_mem r).1 (belowMass_mem r).2 ending H C) := by
  let t := (cascadePick p.steps (fun t => (facts t).giraffe) field).map (·.target)
  have hc : rate feasible t = certainChance := by
    cases e : t with
    | none => rfl
    | some u => exact h u e
  have hb : benefitBelow ∉ t.elim ∅ (fun i => initialTokens (facts i)) := by
    cases t <;> simp [initialTokens,apply_ite (fun x : Finset SelectionToken => benefitBelow ∈ x)]
  have eq (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) :
      (if h : H = 1 then
        SelectionLumped.evaluate (h ▸ C) (SelectionLumped.shape p (t.elim ∅ (fun i => initialTokens (facts i)))
          (pickEnding focus rel (cascadePick p.steps (fun i => (facts i).giraffe) field)) q) (rate feasible t).val
      else some (benefitScore p (t.elim ∅ (fun i => initialTokens (facts i))) q lo hi
        (pickEnding focus rel (cascadePick p.steps (fun i => (facts i).giraffe) field)) H C)) =
        some (benefitScore p (t.elim ∅ (fun i => initialTokens (facts i))) q lo hi
          (pickEnding focus rel (cascadePick p.steps (fun i => (facts i).giraffe) field)) H C) := by
    by_cases e : H = 1
    · subst H
      rw [dif_pos rfl,hc]
      exact (SelectionLumped.formula _ _ hb _ _ lo hi _).symm
    · rw [dif_neg e]
  unfold scorePolicy
  dsimp only
  cases hlink : (cascadePick p.steps (fun t => (facts t).giraffe) field).map (·.target) |>.bind link with
  | none => exact congrArg (fun x => (t,x)) (eq 1 zero_le_one le_rfl)
  | some b =>
    cases hr : reading b with
    | none => simp only [hr]; rfl
    | some r =>
      simp only [hr,Option.bind_some,Option.map_some]
      exact congrArg (fun x => (t,x)) (eq _ (belowMass_mem r).1 (belowMass_mem r).2)

def defaultPolicy := certainPolicy p field facts link reading focus rel H C
  (fun _ => certainChance) (fun _ _ => rfl)

theorem unlinkedField
    (h : ((cascadePick p.steps (fun t => (facts t).giraffe) field).map (·.target)).bind link = none) :
    (scorePolicy p field facts link reading focus rel H C).2 =
      some (selectionG p facts focus rel field H C) := by
  have eq := noLink (fun _ : Unit => none) (fun _ : Unit => readings false)
    (fun _ => p) H C () rfl facts focus rel field
  rw [defaultPolicy]
  simp only [h, ← eq, missionScore]
  cases cascadePick p.steps (fun t => (facts t).giraffe) field <;> rfl

theorem noPick (h : cascadePick p.steps (fun t => (facts t).giraffe) field = none) :
    scorePolicy p field facts link reading focus rel H C =
      (none, some (benefitScore p ∅ 1 zero_le_one le_rfl .stopTheLine H C)) := by
  rw [defaultPolicy]
  simp [h, pickEnding]

namespace Example
def targetLink (l : Bool → Option Bool) (t : Target) := l (decide (t = 2))
def store (b : Bool) := some (readings b)

theorem singleton (l : Bool → Option Bool) (m : Bool) :
    scorePolicy policy [ticket m] SelectionBenefitScore.facts (targetLink l) store
      1 R20Step.outerExampleRelation 1 pref = (some (ticket m).target, some (scores l m)) := by
  have ht : targetLink l (ticket m).target = l m := by cases m <;> rfl
  have hp := picked m; unfold pick at hp
  rw [defaultPolicy]
  simp only [scores, missionScore, pick, hp, Option.map_some, Option.bind_some, ht]
  cases l m <;> rfl

def roster := [ticket false, ticket true]
def placed (t : Target) : SelectionFacts :=
  { SelectionBenefitScore.facts t with placedWork := decide (t = 1) }
def second : SelectionPolicy := ⟨policy.patterns, [.readyGate, .gate (fun c => decide (c.target = 2))]⟩
def extra : SelectionPolicy := ⟨[.onlyWhatCanStartNow, .servesAWay], policy.steps⟩
def run (pol : SelectionPolicy) := scorePolicy pol roster placed (targetLink links) store
  1 R20Step.outerExampleRelation 1 pref

theorem placedScore (pol : SelectionPolicy) (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1)
    (edges : ∀ i j, ¬ containmentOrder (pat pol) i j)
    (guards : ∀ i, CascadeTransition.guard (pat pol i) {ready, placedWork})
    (yielded : ∃ i, canBegin ∈ (pat pol i).produces) :
    benefitScore pol {ready, placedWork} q lo hi .focused 1 pref =
      .ok (riskTwo q (11 / 23) (1 / 23) - pol.patterns.length * (1 / 4 : ℝ)) := by
  classical
  have ac : acyclicDescent (containmentOrder (pat pol)) := fun i => not_reach_of_none i (edges i) i
  have fr : enabledFrontier (pat pol) (containmentOrder (pat pol)) {ready, placedWork} = Finset.univ := by
    ext i
    simp only [enabledFrontier, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨guards i, fun j _ => not_reach_of_none i (edges i) j⟩
  have begins : canBegin ∈ coStep (pat pol) {ready, placedWork} := by
    obtain ⟨i, hi⟩ := yielded; rw [coStep, fr]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
  let c := benefitCandidate pol {ready, placedWork} q lo hi .focused
  have adm : ∀ t : Fin 1, PreferenceRiskSeparation.riskAdmissible
      (push (prediction c.initial (coKernel (pat pol)) (t.val + 1)) c.observation) (pref t) :=
    fun t _ d _ _ => by fin_cases t; exact positive d
  have amb (a : ProbabilityKernel Unit (Finset SelectionToken)) : CascadeEFE.ambiguity a c.observation = 0 := by
    have hz (s) : entropy (c.observation.mass s) = 0 := by
      unfold entropy; rw [Finset.sum_eq_zero, neg_zero]
      exact fun d _ => by simp only [c, benefitCandidate, finiteKernel]; split <;> simp
    simp [CascadeEFE.ambiguity, hz]
  change (match (if _ : acyclicDescent (containmentOrder (pat pol)) then
      scoreWithKernel c.initial c.observation (coKernel (pat pol)) 1 pref
    else Except.error .cyclicContainment) with
    | .error d => Except.error d
    | .ok g => Except.ok (g - totalNovelty (pat pol) c.counts c.initial 1)) = _
  rw [dif_pos ac, scoreWithKernel, dif_pos adm]
  simp only [totalG, totalNovelty, Fin.sum_univ_one, stepG, risk, amb, add_zero]
  congr 1; apply congrArg₂ (· - ·)
  · change (∑ d, klTerm (outcome pol {ready, placedWork} q lo hi .focused d) ((pref 0).mass () d)) = _
    unfold outcome; simp_rw [predict pol {ready, placedWork} q lo hi .focused]
    rw [show (Finset.univ : Finset EndingClass) = {.focused, .related, .unrelated, .stopTheLine, .notYetEvaluated} by decide]
    have hb : benefitBelow ∉ coStep (pat pol) {ready, placedWork} := by
      simp [coStep, pat]
      exact fun i _ => (benefitBelow_inert _).2.2
    simp only [predEnding, initialR1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [observedClassR1, begins, hb, pref, classKernel, classPreference, terminalPreference, riskTwo, klTerm]
    split_ifs <;> simp_all
  · simp only [c, expectedNovelty, prediction, benefitCandidate, finiteKernel, initialR1, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [SelectionBenefitScore.frontier, fr]
    simp [novelty_11]; ring

theorem firstPlaced (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) :
    benefitScore policy {ready, placedWork} q lo hi .focused 1 pref =
      .ok (riskTwo q (11 / 23) (1 / 23) - 1 / 4) := by
  simpa [policy] using placedScore policy q lo hi
    (by intro i j; fin_cases i; fin_cases j; simp [containmentOrder, pat, policy, interpret, mkPattern])
    (by intro i; fin_cases i; decide) ⟨⟨0, by decide⟩, by decide⟩

theorem firstScore : run policy = (some 1, some (.ok (riskTwo (1 / 7) (11 / 23) (1 / 23) - 1 / 4))) := by
  rw [run,defaultPolicy]
  have h := firstPlaced (1/7) (by norm_num) (by norm_num)
  change (some 1, some (benefitScore policy {ready, placedWork} (belowMass (readings false))
    _ _ .focused 1 pref)) = _
  congr 2
  simpa [readings, belowMass, capability, b17_below, policy] using h

theorem extraScore : run extra = (some 1, some (.ok (riskTwo (1 / 7) (11 / 23) (1 / 23) - 1 / 2))) := by
  rw [run,defaultPolicy]
  have h := placedScore extra (1/7) (by norm_num) (by norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [containmentOrder, pat, extra, interpret, mkPattern])
    (by intro i; fin_cases i <;> decide) ⟨⟨0, by decide⟩, by decide⟩
  norm_num [extra] at h
  change (some 1, some (benefitScore extra {ready, placedWork} (belowMass (readings false))
    _ _ .focused 1 pref)) = _
  congr 2
  simpa [readings, belowMass, capability, b17_below, extra] using h

theorem secondScore : run second = (some 2, some (.ok (riskTwo (11 / 12) (11 / 23) (1 / 23) - 1 / 4))) := by
  rw [run,defaultPolicy]
  exact congrArg (fun x => (some 2, some x)) exampleScore

theorem different : (run second).2 ≠ (run policy).2 ∧ (run extra).2 ≠ (run policy).2 := by
  rw [firstScore, secondScore, extraScore]
  have lt := minimum (1/7) (by norm_num) (by norm_num) (by norm_num)
  simp only [ne_eq, Option.some.injEq, Except.ok.injEq]
  constructor <;> linarith

theorem missingReading : scorePolicy policy roster placed (targetLink links)
    (fun b => if b then store b else none) 1 R20Step.outerExampleRelation 1 pref = (some 1, none) := rfl

theorem absentLink : scorePolicy policy roster placed (fun _ => none)
    (fun _ : Bool => none) 1 R20Step.outerExampleRelation 1 pref =
      (some 1, some (.ok (riskTwo 1 (11 / 23) (1 / 23) - 1 / 4))) := by
  rw [defaultPolicy]
  exact congrArg (fun x => (some 1, some x)) (firstPlaced 1 zero_le_one le_rfl)

end Example
end
end DarkTower.WarMachine.SelectionCascadeScores
