import DarkTower.WarMachine.SelectionR1
import DarkTower.WarMachine.SelectionGOverChains
namespace DarkTower.WarMachine.SelectionBenefitScore
open SelectionGOverCascades SelectionToken SelectionR1 SelectionGOverChains
open CTauClassPreference CascadeEFE CascadeCoApplyG CascadeCoApplyGNovelty
open Proof2.ContainmentOrder Proof2.CoApplicationKernel Holes
noncomputable section
def benefitCandidate (p : SelectionPolicy) (base : Finset SelectionToken)
    (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (ending : EndingClass) :
    CandidateN (Fin p.patterns.length) SelectionToken where
  patterns := some (fun i => interpret (p.patterns.get i))
  initial := finiteKernel (fun _ => initialR1 q base)
    (fun _ s => add_nonneg (ite_nonneg lo le_rfl) (ite_nonneg (sub_nonneg.mpr hi) le_rfl))
    (fun _ => initialR1_sum q base)
  observation := finiteKernel (fun s e => if observedClassR1 ending s = e then 1 else 0)
    (by intros; split_ifs <;> norm_num) (by intro s; simp)
  counts := fun _ => (1, 1)
  counts_pos := fun _ => ⟨one_pos, one_pos⟩
def benefitScore (p : SelectionPolicy) (base : Finset SelectionToken)
    (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) (ending : EndingClass)
    (H : ℕ) (C : Fin H → ProbabilityKernel Unit EndingClass) : Except CascadeCoApplyG.Refusal ℝ :=
  GOverCascades.cascadeGrainG (benefitCandidate p base q lo hi ending) H C
variable (p : SelectionPolicy) (base : Finset SelectionToken) (q : ℝ)
  (lo : 0 ≤ q) (hi : q ≤ 1) (e : EndingClass)
theorem mass : ∑ s, (benefitCandidate p base q lo hi e).initial.mass () s = 1 :=
  initialR1_sum q base
def pat (i : Fin p.patterns.length) := interpret (p.patterns.get i)
theorem frontier (s : Finset SelectionToken) :
    enabledFrontier (pat p) (containmentOrder (pat p)) (insert benefitBelow s) =
      enabledFrontier (pat p) (containmentOrder (pat p)) s := by
  ext i
  simp only [enabledFrontier, Finset.mem_filter, pat,
    CascadeInertToken.guard_insert_iff (benefitBelow_inert _)]
theorem move (s : Finset SelectionToken) :
    coStep (pat p) (insert benefitBelow s) = insert benefitBelow (coStep (pat p) s) := by
  simp [coStep, frontier]
theorem predict (d : EndingClass) :
    (push (prediction (benefitCandidate p base q lo hi e).initial (coKernel (pat p)) 1)
      (benefitCandidate p base q lo hi e).observation).mass () d =
      predEnding (initialR1 q (coStep (pat p) base)) e d := by
  simp only [prediction, push, finiteKernel, benefitCandidate, coKernel,
    coApplyKernel_one (pat p) (fun i => by unfold pat; cases p.patterns.get i <;> rfl)]
  simp only [initialR1, predEnding, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, move]
  simp only [mul_ite, mul_one, mul_zero, ← ite_and, and_comm (a := observedClassR1 e _ = d)]
  simp only [ite_and, Finset.sum_ite_eq', Finset.mem_univ, if_true]
def outcome (d : EndingClass) :=
  (push (prediction (benefitCandidate p base q lo hi e).initial (coKernel (pat p)) 1)
    (benefitCandidate p base q lo hi e).observation).mass () d
theorem endings (hb : benefitBelow ∉ base) (hc : canBegin ∈ coStep (pat p) base)
    (hne : e ≠ .unrelated) :
    outcome p base q lo hi e e = q ∧ outcome p base q lo hi e .unrelated = 1 - q := by
  unfold outcome; rw [predict, predict]
  have h : benefitBelow ∉ coStep (pat p) base := by
    simp [coStep, hb, pat]
    exact fun i _ => (benefitBelow_inert _).2.2
  exact ⟨predEnding_class _ _ _ h hc hne, predEnding_unrelated _ _ _ h hc hne⟩
theorem blocked (hc : canBegin ∉ coStep (pat p) base) :
    outcome p base q lo hi e .notYetEvaluated = 1 := by
  unfold outcome; rw [predict]
  simp only [predEnding, initialR1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [observedClassR1, hc, show canBegin ≠ benefitBelow by decide]
abbrev policy : SelectionPolicy := ⟨[.onlyWhatCanStartNow], [.readyGate]⟩
def facts : R20Step.Target → SelectionFacts := fun _ => ⟨⟨.ready, 0, 0⟩, false, false, false, false⟩
def field : List R20Step.Candidate := [⟨1, 1⟩]
def pref := classKernel 1
theorem ac : acyclicDescent (containmentOrder (pat policy)) := by
  intro i; exact not_reach_of_none i (fun j h => h.1 (by fin_cases i; fin_cases j; rfl)) i
theorem front : enabledFrontier (pat policy) (containmentOrder (pat policy)) {ready} = {0} := by
  ext i
  have hg : CascadeTransition.guard (pat policy i) {ready} := by fin_cases i; exact onlyWhatCanStartNow_fires_on_ready
  simp only [enabledFrontier, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine iff_of_true ⟨hg, fun j _ => ?_⟩ (by fin_cases i; rfl)
  rw [show j = i by fin_cases j; fin_cases i; rfl]; exact ac i
theorem readyStep : coStep (pat policy) {ready} = {ready, canBegin} := by
  unfold coStep; rw [front]; simp [pat, policy, interpret, mkPattern]
theorem positive (d : EndingClass) : 0 < (pref 0).mass () d := by
  cases d <;> norm_num [pref, classKernel, classPreference, terminalPreference]
theorem reduce (c : CandidateN (Fin policy.patterns.length) SelectionToken)
    (h : c.patterns = some (pat policy))
    (det : ∀ s d, c.observation.mass s d = 0 ∨ c.observation.mass s d = 1) :
    GOverCascades.cascadeGrainG c 1 pref =
      .ok ((∑ d, klTerm ((push (prediction c.initial (coKernel (pat policy)) 1)
        c.observation).mass () d) ((pref 0).mass () d)) -
        expectedNovelty (pat policy) c.counts c.initial 0) := by
  have adm : ∀ t : Fin 1, PreferenceRiskSeparation.riskAdmissible
      (push (prediction c.initial (coKernel (pat policy)) (t.val + 1)) c.observation) (pref t) :=
    fun t _ d _ _ => by fin_cases t; exact positive d
  have amb (a : ProbabilityKernel Unit (Finset SelectionToken)) : CascadeEFE.ambiguity a c.observation = 0 := by
    have hz (s) : entropy (c.observation.mass s) = 0 := by
      unfold entropy; rw [Finset.sum_eq_zero, neg_zero]
      exact fun d _ => by rcases det s d with z | z <;> simp [z]
    simp [CascadeEFE.ambiguity, hz]
  simp only [GOverCascades.cascadeGrainG, scoreCascadeCoN, scoreCascadeCo, h, dif_pos ac,
    scoreWithKernel, dif_pos adm, totalG, totalNovelty, Fin.sum_univ_one, stepG, risk, amb, add_zero]
  rfl
theorem score (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1) :
    benefitScore policy {ready} q lo hi .focused 1 pref =
      .ok (riskTwo q (11 / 23) (1 / 23) - 1 / 4) := by
  unfold benefitScore; rw [reduce _ rfl (by intros; simp only [benefitCandidate, finiteKernel]; split <;> simp)]
  congr 1; apply congrArg₂ (· - ·)
  · simp_rw [predict policy {ready} q lo hi .focused]
    rw [readyStep]
    rw [show (Finset.univ : Finset EndingClass) = {.focused, .related, .unrelated, .stopTheLine, .notYetEvaluated} by decide]
    simp only [predEnding, initialR1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp [observedClassR1, pref, classKernel, classPreference, terminalPreference, riskTwo, klTerm]
    split_ifs <;> simp_all
  · simp only [expectedNovelty, prediction, benefitCandidate, finiteKernel, initialR1, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [frontier, front]
    simp [novelty_11]; ring
theorem unlinked : benefitScore policy {ready} 1 zero_le_one le_rfl .focused 1 pref =
    selectionG policy facts 1 R20Step.outerExampleRelation field 1 pref := by
  rw [score]; unfold selectionG
  rw [reduce _ rfl (by intros; simp only [selectionCandidate, SelectionGOverCascades.observationKernel, finiteKernel]; split <;> simp)]
  change _ = Except.ok ((∑ d, klTerm ((push (prediction (point {ready}) (coKernel (pat policy)) 1)
    (SelectionGOverCascades.observationKernel .focused)).mass () d) ((pref 0).mass () d)) -
    expectedNovelty (pat policy) (fun _ => (1, 1)) (point {ready}) 0)
  rw [expectedNovelty_point _ (fun i => by fin_cases i; rfl)]
  simp_rw [push_pointMass _ _ _ (prediction_point (pat policy) (fun i => by fin_cases i; rfl) {ready} 1)]
  simp only [coTraj, novelty_11]; rw [readyStep, front]
  simp [SelectionGOverCascades.observationKernel, finiteKernel, observedClass, klTerm, pref,
    classKernel, classPreference, terminalPreference, riskTwo]
theorem b17 : benefitScore policy {ready} (1 - 6 / 7) (by norm_num) (by norm_num) .focused 1 pref =
    .ok (riskTwo (1 / 7) (11 / 23) (1 / 23) - 1 / 4) := by rw [score, b17_below]
theorem order : ∃ a b : ℝ, benefitScore policy {ready} 1 zero_le_one le_rfl .focused 1 pref = .ok a ∧
    benefitScore policy {ready} 0 le_rfl zero_le_one .focused 1 pref = .ok b ∧ a < b :=
  ⟨_, _, score _ _ _, score _ _ _, sub_lt_sub_right (risk_certain_below_lt _ _ (by norm_num) (by norm_num)) _⟩
theorem idle : benefitScore policy ∅ q lo hi .focused 1 pref = .ok (-Real.log (3 / 23) - 0) := by
  have hf : enabledFrontier (pat policy) (containmentOrder (pat policy)) ∅ = ∅ := by
    simp [enabledFrontier, pat, policy, interpret, mkPattern, CascadeTransition.guard]
  unfold benefitScore
  rw [reduce _ rfl (by intros; simp only [benefitCandidate, finiteKernel]; split <;> simp)]
  congr 1; apply congrArg₂ (· - ·)
  · simp_rw [predict policy ∅ q lo hi .focused]
    rw [coStep_empty _ _ hf]
    simp only [predEnding, initialR1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_eq_single .notYetEvaluated]
    · simp [observedClassR1, klTerm, pref, classKernel, classPreference, terminalPreference]
      rw [← Real.log_inv]; norm_num
    · intro d _ hd; simp [observedClassR1, Ne.symm hd, klTerm]
    · simp
  · simp only [expectedNovelty, prediction, benefitCandidate, finiteKernel, initialR1, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [frontier, hf]; simp
end
end DarkTower.WarMachine.SelectionBenefitScore
