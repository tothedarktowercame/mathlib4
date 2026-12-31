import DarkTower.WarMachine.SelectionCascadeScores

/-!
Each action is a cascade index. Its pick names the mission. At horizon one the
trial uses that row's predicted ending and expected novelty, so its G is the
row's score. All successful rows qualify, including other endings and no pick.
A missing reading or refused score excludes the whole menu from trial formation.
Menu construction, rank, ties, budget, explanation and longer rollouts are open.
-/
namespace DarkTower.WarMachine.SelectionCascadeTrial
open DarkTower.AIF PolicyPrecision PolicyRollout PolicyHorizon
open SelectionCascadeScores SelectionGOverCascades SelectionToken SelectionBenefitScore SelectionR1
open R1ThreeAxes CTauClassPreference CascadeEFE CascadeCoApplyG CascadeCoApplyGNovelty
open Holes Proof2.ContainmentOrder
open R20Step (Target cascadePick)
noncomputable section
structure Menu (n : ℕ) (B : Type) where
  policies : Fin n → SelectionPolicy
  field : List R20Step.Candidate
  facts : Target → SelectionFacts
  link : Target → Option B
  reading : B → Option (R1ThreeAxes.Belief BenefitState)
  focus : Target
  rel : Target → Target → R20Step.TargetRelation
  C : Fin 1 → ProbabilityKernel Unit EndingClass
  feasible : Target → SelectionLumped.Chance := fun _ => SelectionLumped.certainChance
variable {n : ℕ} {B : Type} (m : Menu n B)
def row (i : Fin n) := scorePolicy (m.policies i) m.field m.facts m.link m.reading m.focus m.rel 1 m.C m.feasible
def pick (i : Fin n) := (row m i).1
def score (i : Fin n) := (row m i).2
def Admitted := ∀ i, ∃ g, score m i = some (.ok g)
theorem refused (i : Fin n) (d : CascadeCoApplyG.Refusal) (hr : score m i = some (.error d)) : ¬ Admitted m := by
  intro h; obtain ⟨g, hg⟩ := h i; rw [hr] at hg; cases hg
def source (i : Fin n) : Option (CandidateN (Fin (m.policies i).patterns.length) SelectionToken) :=
  let c := cascadePick (m.policies i).steps (fun t => (m.facts t).giraffe) m.field
  let t := c.map (·.target)
  let s := t.elim ∅ (fun k => initialTokens (m.facts k))
  let e := pickEnding m.focus m.rel c
  match t.bind m.link with
  | none => some (benefitCandidate (m.policies i) s 1 zero_le_one le_rfl e)
  | some b => (m.reading b).map fun r =>
      benefitCandidate (m.policies i) s (belowMass r) (belowMass_mem r).1 (belowMass_mem r).2 e
def predictionOf (i : Fin n) (c : CandidateN (Fin (m.policies i).patterns.length) SelectionToken) :=
  push (prediction c.initial (coKernel (pat (m.policies i))) 1) c.observation

def forecastOf (i : Fin n) (c : CandidateN (Fin (m.policies i).patterns.length) SelectionToken) :=
  SelectionFeasibility.mix (rate m.feasible (pick m i)).val ((predictionOf m i c).mass ())

def inputs (i : Fin n) := (source m i).map fun c =>
  (forecastOf m i c, expectedNovelty (pat (m.policies i)) c.counts c.initial 0)

theorem scored (i : Fin n) : score m i = SelectionLumped.assess m.C (inputs m i) := by
  unfold score inputs forecastOf predictionOf pick row scorePolicy source
  dsimp only
  let t := (cascadePick (m.policies i).steps (fun t => (m.facts t).giraffe) m.field).map (·.target)
  have hb : benefitBelow ∉ t.elim ∅ (fun j => initialTokens (m.facts j)) := by
    cases t <;> simp [initialTokens,apply_ite (fun x : Finset SelectionToken => benefitBelow ∈ x)]
  cases e : (cascadePick (m.policies i).steps (fun t => (m.facts t).giraffe) m.field).map (·.target) |>.bind m.link with
  | none =>
    simp only [Option.map_some,dif_pos trivial,SelectionLumped.evaluate]
    rw [SelectionLumped.forecastTerms _ _ hb _ _ zero_le_one le_rfl]
  | some b =>
    cases h : m.reading b with
    | none => simp only [h]; rfl
    | some v =>
      simp only [h,Option.bind_some,Option.map_some,dif_pos trivial,SelectionLumped.evaluate]
      rw [SelectionLumped.forecastTerms _ _ hb _ _ (belowMass_mem v).1 (belowMass_mem v).2]

variable (h : Admitted m)
def candidate (i : Fin n) := (source m i).get (by
  obtain ⟨g, hg⟩ := h i; rw [scored,inputs] at hg
  cases hs : source m i <;> simp_all [SelectionLumped.assess])
def law (i : Fin n) :=
  let c := candidate m h i
  let r := rate m.feasible (pick m i)
  finiteKernel (fun _ : Unit => forecastOf m i c)
    (fun _ d => add_nonneg (mul_nonneg r.property.1 ((predictionOf m i c).nonnegative () d))
      (ite_nonneg (sub_nonneg.mpr r.property.2) le_rfl))
    (fun _ => by simp [forecastOf,SelectionFeasibility.mix,Finset.sum_add_distrib,← Finset.mul_sum,kernel_sum])
def info (i : Fin n) := expectedNovelty (pat (m.policies i)) (candidate m h i).counts
  (candidate m h i).initial 0
theorem terms (i : Fin n) {g : ℝ} (hg : score m i = some (.ok g)) :
    PreferenceRiskSeparation.riskAdmissible (law m h i) (m.C 0) ∧
    (∑ d, klTerm ((law m h i).mass () d) ((m.C 0).mass () d)) - info m h i = g := by
  let c := candidate m h i
  have hs : source m i = some c := (Option.some_get _).symm
  rw [scored,inputs,hs,Option.map_some,SelectionLumped.assess] at hg
  split at hg
  · rename_i adm
    exact ⟨fun _ d _ hd => adm d hd,Except.ok.inj (Option.some.inj hg)⟩
  · cases hg
variable [NeZero n] (E : Habit (Policy (Fin n) 1)) (β : PolicyTemperature)
abbrev S (n : ℕ) := Fin n × EndingClass
def trial : Trial (S n) EndingClass (Fin n) 1 where
  gen := ⟨⟨fun i _ s => if s.1 = i then (law m h i).mass () s.2 else 0,
    fun i _ s => ite_nonneg ((law m h i).nonnegative _ _) le_rfl,
    fun i _ => by simp [Fintype.sum_prod_type, kernel_sum],
    fun s d => if d = s.2 then 1 else 0, fun _ _ => ite_nonneg zero_le_one le_rfl,
    fun _ => by simp, fun s => if s = (0, .focused) then 1 else 0,
    fun _ => ite_nonneg zero_le_one le_rfl, by simp⟩,
    Preference.constant ((m.C 0).mass ()) ((m.C 0).nonnegative ()), E⟩
  betaPrior := β
  horizon_pos := Nat.one_pos
  novelty := fun _ s => info m h s.1
  novelty_nonneg := fun _ s => expectedNovelty_nonneg _ _ (candidate m h s.1).counts_pos _ _
def bel := (trial m h E β).softBeliefUnder (fun _ (_ : Unit) => 1) (by intros; norm_num) (fun _ _ => 0)
def free := (trial m h E β).softFreeEnergy (fun _ (_ : Unit) => 1) (by intros; norm_num) (fun _ _ => 0)
theorem seen (π : Policy (Fin n) 1) : (bel m h E β π 0).isSome :=
  (trial m h E β).softBeliefUnder_isSome_of_pos _ _ _ (fun _ _ => one_pos) π 0
theorem freeZero (π : Policy (Fin n) 1) : free m h E β π 0 = 0 := by
  let x := trial m h E β
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (seen m h E β π)
  change x.softStepFreeEnergy _ _ _ π 0 = 0
  rw [x.softStepFreeEnergy_zero _ _ _ π hb, predictedState_noTransition]
  simp [softEvidence, softLikelihood, initialBeliefAsBelief, x, trial]
theorem exactG (π : Policy (Fin n) 1) {g : ℝ} (hg : score m (π 0) = some (.ok g)) :
    (trial m h E β).gFrom (bel m h E β) π 0 = ↑g := by
  let x := trial m h E β
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (seen m h E β π)
  change x.gFrom (bel m h E β) π 0 = _
  let M := planningModel x.gen.model b
  let σ := policySeq (Nat.sub_pos_of_lt (show 0 < 1 from Nat.one_pos)) (restOfPolicy π 0)
  let i := π 0
  have r (s) : rolloutState M σ 1 s = if s.1 = i then (law m h i).mass () s.2 else 0 := by
    change (∑ y, (if s.1 = i then (law m h i).mass () s.2 else 0) * b.p y) = _
    rw [← Finset.mul_sum, b.sum_one, mul_one]
  have pred (d) : predictedOutcome M σ 1 d = (law m h i).mass () d := by
    simp only [predictedOutcome, r, M, planningModel_A]
    simp [x, trial, Fintype.sum_prod_type]
  have t := terms m h i hg
  simp only [Trial.gFrom, hb, dif_pos Nat.one_pos, AIF.expectedFreeEnergy, horizonEFE_one,
    Trial.noveltyFrom, Nat.sub_zero, Fin.sum_univ_one]
  change stepTerm M σ 1 (x.gen.C.shift 0).mass - ↑(x.noveltyStep M σ 1) = _
  unfold stepTerm stepRisk
  rw [if_neg (fun ⟨d, hd, he⟩ => (t.1 () d (by simp [law, finiteKernel])
    (by rw [← pred]; exact hd.ne')).ne' he)]
  simp only [pred, stepAmbiguity, rowEntropy, Trial.noveltyStep, r, M, planningModel_A]
  simp [x, trial, Fintype.sum_prod_type, Preference.shift, ← Finset.sum_mul, kernel_sum]
  rw [← EReal.coe_sub, ← t.2]
  congr 2
  exact Finset.sum_congr rfl fun d _ => by
    by_cases hz : (law m h i).mass () d = 0
    · simp [klTerm, hz]
    · simp [klTerm, hz, lt_of_le_of_ne ((law m h i).nonnegative () d) (Ne.symm hz)]
def mass (i : Fin n) := (trial m h E β).actionMassFrom (bel m h E β) (free m h E β) β 0 Nat.one_pos i
variable (g : Fin n → ℝ) (ok : ∀ i, score m i = some (.ok (g i)))
include ok in
theorem taskMass (i : Fin n) : mass m h E β i =
    extendedPolicyPosterior β E (fun _ => 0) (fun π => ↑(g (π 0))) (fun _ => i) := by
  rw [mass, SituatedReturnDominance.actionMassFrom_zero_eq_posterior]
  simp only [Trial.posteriorFrom, freeZero, exactG m h E β _ (ok _)]
  rfl
variable {k : ℝ} (w : ∀ π, E.weight π = k)
include ok w in
theorem massLt (hk : 0 < k) {i j : Fin n} (lt : g i < g j) :
    mass m h E β j < mass m h E β i := by
  rw [taskMass m h E β g ok, taskMass m h E β g ok]
  unfold extendedPolicyPosterior
  let f (π : Policy (Fin n) 1) := ENNReal.ofReal (k * Real.exp (-(policyPrecision β * g (π 0))))
  have hw (π) : extendedPolicyWeight β E (fun _ => 0) (fun p => ↑(g (p 0))) π = f π := by
    simp [f, extendedPolicyWeight, w, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe, ENNReal.ofReal_mul hk.le]
  simp_rw [hw]
  apply ENNReal.div_lt_div_right
  · exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (mul_pos hk (Real.exp_pos _)))
      (Finset.single_le_sum (f := f) (fun _ _ => zero_le) (Finset.mem_univ (fun _ => i)))).ne'
  · exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  · apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hk (Real.exp_pos _))).mpr
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg
      (mul_lt_mul_of_pos_left lt (policyPrecision_pos β)))) hk
include ok w in
theorem selected (i : Fin n) (least : ∀ j, g i ≤ g j) :
    (trial m h E β).SelectsFrom (bel m h E β) (free m h E β) β 0 Nat.one_pos i := by
  intro j
  by_cases hk : 0 < k
  · rcases (least j).eq_or_lt with eq | lt
    · rw [← mass, ← mass, taskMass m h E β g ok, taskMass m h E β g ok]
      simp [extendedPolicyPosterior, extendedPolicyWeight, w, eq]
    · exact (massLt m h E β g ok w hk lt).le
  · rw [← mass, ← mass, taskMass m h E β g ok, taskMass m h E β g ok]
    simp [extendedPolicyPosterior, extendedPolicyWeight, w, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hk)]

namespace Example
variable (β : PolicyTemperature)
open SelectionCascadeScores.Example SelectionMissionScore
def menu : Menu 3 Bool :=
  ⟨![policy, second, extra], roster, placed, targetLink links, store, 1, R20Step.outerExampleRelation, pref, fun _ => SelectionLumped.certainChance⟩
def R (q : ℝ) := riskTwo q (11/23) (1/23)
def values : Fin 3 → ℝ := ![R (1/7) - 1/4, R (11/12) - 1/4, R (1/7) - 1/2]
theorem ok3 (i : Fin 3) : score menu i = some (.ok (values i)) := by
  fin_cases i
  · exact congrArg Prod.snd firstScore
  · exact congrArg Prod.snd secondScore
  · exact congrArg Prod.snd extraScore
def admitted : Admitted menu := fun i => ⟨_, ok3 i⟩
theorem three (E : Habit (Policy (Fin 3) 1)) (π : Policy (Fin 3) 1) :
    (trial menu admitted E β).gFrom (bel menu admitted E β) π 0 = ↑(values (π 0)) :=
  exactG _ _ _ _ _ (ok3 _)
theorem order : values 1 < values 2 ∧ values 2 < values 0 := by
  have a := Real.log_lt_log (show (0:ℝ) < 1 / 4 by norm_num)
    (show (1:ℝ)/4 < (1/7)/(11/23) by norm_num)
  have b := Real.log_lt_log (show (0:ℝ) < 8 by norm_num)
    (show (8:ℝ) < (1-1/7)/(1/23) by norm_num)
  rw [show (1:ℝ)/4 = (2^2)⁻¹ by norm_num, Real.log_inv, Real.log_pow] at a
  rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at b
  have c := Real.log_lt_log (show (0:ℝ) < 23/12 by norm_num) (show (23:ℝ)/12 < 2 by norm_num)
  change R (11/12) - 1/4 < R (1/7) - 1/2 ∧ R (1/7) - 1/2 < R (1/7) - 1/4
  unfold R riskTwo
  rw [show (11:ℝ)/12/(11/23) = 23/12 by norm_num, show (1-(11:ℝ)/12)/(1/23) = 23/12 by norm_num]
  norm_num at a b ⊢
  linarith [Real.log_two_gt_d9]
theorem least : (trial menu admitted (Habit.uniform _) β).SelectsFrom
    (bel menu admitted (Habit.uniform _) β) (free menu admitted (Habit.uniform _) β) β 0 Nat.one_pos 1 := by
  apply selected _ _ _ _ values ok3 (fun _ => rfl)
  intro j; fin_cases j
  · exact (order.1.trans order.2).le
  · exact le_rfl
  · exact order.1.le
theorem samePick : pick menu 0 = some 1 ∧ pick menu 2 = some 1 ∧
    mass menu admitted (Habit.uniform _) β 0 < mass menu admitted (Habit.uniform _) β 2 :=
  ⟨rfl, rfl, massLt _ _ _ _ values ok3 (fun _ => rfl) one_pos order.2⟩
def two (l : Bool → Option Bool) : Menu 2 Bool :=
  { menu with policies := ![policy, second], link := targetLink l, facts := SelectionBenefitScore.facts }
theorem boolOK (l : Bool → Option Bool) (i : Fin 2) :
    score (two l) i = some (.ok (SelectionMissionChoice.G l (decide (i = 1)))) := by
  fin_cases i
  · exact (congrArg Prod.snd (singleton l false)).trans (SelectionMissionChoice.ok l false)
  · exact (congrArg Prod.snd (singleton l true)).trans (SelectionMissionChoice.ok l true)
def twoOK (l : Bool → Option Bool) : Admitted (two l) := fun i => ⟨_, boolOK l i⟩
theorem recovered (E : Habit (Policy (Fin 2) 1)) (l : Bool → Option Bool) (π : Policy (Fin 2) 1) :
    (trial (two l) (twoOK l) E β).gFrom (bel (two l) (twoOK l) E β) π 0 =
      ↑(SelectionMissionChoice.G l (decide (π 0 = 1))) := exactG _ _ _ _ _ (boolOK l _)
theorem missing : ¬ Admitted { menu with reading := fun b => if b then store b else none } := by
  intro valid; obtain ⟨g, hg⟩ := valid 0
  change (none : SelectionMissionChoice.Score) = some (.ok g) at hg; cases hg
end Example
end
end DarkTower.WarMachine.SelectionCascadeTrial
