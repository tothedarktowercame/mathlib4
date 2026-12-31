import DarkTower.WarMachine.SelectionExplanation

/-!
The live comparison uses the empty chain on the menu's own facts and
preference, and unit habit weights. The menu fixes horizon one. Budget
refusal precedes scoring, and a failed stop score prevents comparison.
The source of a learned habit, the temperature and draw remain open.
-/
namespace DarkTower.WarMachine.SelectionLiveInputs
open SelectionGOverCascades SelectionGOverChains SelectionCascadeTrial
open CTauClassPreference CascadeEFE CascadeCoApplyG CascadeCoApplyGNovelty
open SelectionExplanation SelectionBoundedChoice DarkTower.AIF Carriers PolicyPrecision
open Proof2.ContainmentOrder
open R20Step (Target)
noncomputable section
def stopScore (f : Target → SelectionFacts) (H : ℕ) (C : Fin H → ProbabilityKernel Unit EndingClass) :=
  chainG [] [] f .stopTheLine H C
def stopValue (f : Target → SelectionFacts) (H : ℕ) (C : Fin H → ProbabilityKernel Unit EndingClass) :=
  (stopScore f H C).toOption

variable {B O : Type} [DecidableEq B] {L : CascadeSpec.Library} {n : ℕ} (x : Input B O L n)
def Live : Prop := stopValue (m x).facts 1 (m x).C = some x.stopG ∧ x.E = Habit.uniform _
theorem support (h : Live x) (hn : 0 < n) : 0 < ∑ π, x.E.weight π := by
  rw [h.2]
  exact Finset.sum_pos (fun _ _ => one_pos) ⟨fun _ => ⟨0,hn⟩, Finset.mem_univ _⟩

abbrev Failure (n : ℕ) := CascadeCoApplyG.Refusal ⊕ SelectionBudget.Refusal n
def liveRun (β : PolicyTemperature) (draw : Option SelectionDraw.Draw) :
    Except (Failure n) (SelectionBudget.Outcome n) :=
  if x.budget < cost x then .error (.inr (.overBudget (cost x) x.budget))
  else match stopScore (m x).facts 1 (m x).C with
    | .error d => .error (.inl d)
    | .ok g => (Bounded.run _ _ _ x.full (Habit.uniform _) β g draw x.budget).mapError Sum.inr
theorem stopRefusal (β : PolicyTemperature) (draw : Option SelectionDraw.Draw)
    (hw : cost x ≤ x.budget) {d} (hd : stopScore (m x).facts 1 (m x).C = .error d) :
    liveRun x β draw = .error (.inl d) := by
  rw [liveRun, if_neg (not_lt.mpr hw), hd]
theorem liveRun_eq (h : Live x) :
    liveRun x x.β x.draw = (SelectionExplanation.run x).mapError Sum.inr := by
  have hs : stopScore (m x).facts 1 (m x).C = .ok x.stopG := by
    have e := h.1
    unfold stopValue at e
    cases hs : stopScore (m x).facts 1 (m x).C <;> simp [hs,Except.toOption] at e
    rw [e]
  unfold liveRun SelectionExplanation.run
  split
  · rename_i hw
    rw [Bounded.refusesOver _ _ _ _ _ _ _ _ _ hw]
    rfl
  · rw [hs, h.2]
theorem checked {e} (h : Live x) (v : Valid x e) :
    stopValue (m x).facts 1 (m x).C = some e.stopG ∧ liveRun x x.β x.draw = e.outcome.mapError Sum.inr := by
  rw [v.stopG, v.outcome, liveRun_eq x h]
  exact ⟨h.1,rfl⟩
theorem rowBelowStop (h : Live x) (i : Fin n) (hp : (pick (m x) i).isSome)
    {r v : ℝ} (hr : stopValue (m x).facts 1 (m x).C = some r) (hg : score (m x) i = some (.ok (r - v))) :
    SelectionDecision.eligible (m x) x.stopG i ↔ 0 < v := by
  have eq := Option.some.inj (hr.symm.trans h.1)
  simp [SelectionDecision.eligible, hp, hg, eq]
theorem equalStop (i : Fin n) (hg : score (m x) i = some (.ok x.stopG)) :
    ¬ SelectionDecision.eligible (m x) x.stopG i := by
  simp [SelectionDecision.eligible, hg]
theorem massOrder [NeZero n] (h : Live x) (a : Admitted (m x)) (g : Fin n → ℝ)
    (ok : ∀ i, score (m x) i = some (.ok (g i))) (i j : Fin n) :
    mass (m x) a x.E x.β j < mass (m x) a x.E x.β i ↔ g i < g j := by
  rw [h.2]
  have lt {i j : Fin n} (z : g i < g j) := massLt (m x) a (Habit.uniform _) x.β g ok (fun _ => rfl) one_pos z
  refine ⟨fun z => ?_, lt⟩
  rcases lt_trichotomy (g i) (g j) with l | e | l
  · exact l
  · rw [taskMass _ _ _ _ _ ok, taskMass _ _ _ _ _ ok] at z
    simp [extendedPolicyPosterior,extendedPolicyWeight,Habit.uniform,e] at z
  · exact (z.not_gt (lt l)).elim
theorem stopOne (f : Target → SelectionFacts) (C : Fin 1 → ProbabilityKernel Unit EndingClass)
    : stopScore f 1 C = if 0 < (C 0).mass () .notYetEvaluated then
      .ok (-Real.log ((C 0).mass () .notYetEvaluated)) else .error .inadmissibleRisk := by
  let c := chainCandidate [] [] f .stopTheLine
  have ac : acyclicDescent (containmentOrder (chainFam [] [])) := fun i => Fin.elim0 i.1
  have obs (s) (d) : c.observation.mass s d = if d = .notYetEvaluated then 1 else 0 := by
    simp [c,chainCandidate,chainObservationKernel,finiteKernel,chainObsClass,eq_comm]
  have law (d) : (push (prediction c.initial (coKernel (chainFam [] [])) 1) c.observation).mass () d =
      if d = .notYetEvaluated then 1 else 0 := by
    simp only [push,finiteKernel,obs, mul_ite, mul_one, mul_zero]
    split
    · exact kernel_sum _ _
    · simp
  change scoreCascadeCoN c 1 C = _
  simp only [scoreCascadeCoN,scoreCascadeCo,show c.patterns = some (chainFam [] []) from rfl,
    dif_pos ac,scoreWithKernel]
  by_cases pos : 0 < (C 0).mass () .notYetEvaluated
  · rw [if_pos pos]
    have adm : ∀ t : Fin 1, PreferenceRiskSeparation.riskAdmissible
        (push (prediction c.initial (coKernel (chainFam [] [])) (t.val + 1)) c.observation) (C t) := by
      intro t u d _ hd
      fin_cases t
      cases u
      rw [law] at hd
      by_cases eq : d = .notYetEvaluated
      · exact eq ▸ pos
      · simp [eq] at hd
    simp only [dif_pos adm,totalG,Fin.sum_univ_one,stepG]
    rw [show totalNovelty (chainFam [] []) c.counts c.initial 1 = 0 from stopping_no_novelty f 1 C]
    have amb : ambiguity (prediction c.initial (coKernel (chainFam [] [])) 1) c.observation = 0 := by
      simp [CascadeEFE.ambiguity,CascadeEFE.entropy,obs]
    simp only [Fin.val_zero, zero_add, amb, add_zero, sub_zero]
    congr 1
    unfold CascadeEFE.risk
    rw [Finset.sum_eq_single .notYetEvaluated]
    · simp [law,klTerm,Real.log_inv]
    · intro d _ hd; simp [law,hd,klTerm]
    · simp
  · rw [if_neg pos, dif_neg]
    · intro adm
      apply pos
      apply adm 0 () .notYetEvaluated (by simp [push,finiteKernel])
      simp only [Fin.val_zero, zero_add, law, if_true]
      exact one_ne_zero

namespace Example
open SelectionExplanation.Example (first second A C G)
open SelectionBenefitScore (pref positive)
open SelectionR1
abbrev stop := Real.log (23/3)
theorem value (f : Target → SelectionFacts) : stopValue f 1 pref = some stop := by
  rw [stopValue,stopOne f pref,if_pos (positive _)]
  have eq : (pref 0).mass () .notYetEvaluated = 3/23 := by norm_num [pref,classKernel,classPreference,terminalPreference]
  rw [eq]
  change some (-Real.log (3/23)) = some stop
  rw [← Real.log_inv]; norm_num [stop]
theorem noStop (f : Target → SelectionFacts) :
    stopScore f 1 (fun _ => point .focused) = .error .inadmissibleRisk := by
  rw [stopOne]
  simp [point,finiteKernel]
theorem lower : G < stop := by
  exact lt_trans (SelectionCandidateReading.Example.lower false) (sub_lt_self stop (by norm_num : (0 : ℝ) < 1/4))
variable (β : PolicyTemperature)
abbrev one := first β stop
def two := {second β stop with budget := 24}
theorem firstLive : Live (one β) := ⟨value _,rfl⟩
theorem secondLive : Live (two β) := ⟨value _,rfl⟩
theorem eligible : SelectionDecision.eligible (m (one β)) (one β).stopG 0 :=
  ⟨by rw [show m (one β) = A from rfl, SelectionBenefitRequired.Example.scoreNow.1]; rfl,
    G, SelectionBenefitRequired.Example.scoreNow.2,lower⟩
theorem choosesA :
    liveRun (one β) β none = .ok ⟨42,42,.chosen (SelectionDecision.key A SelectionBenefitRequired.Example.keys 0)
      {0} {SelectionDecision.key A SelectionBenefitRequired.Example.keys 0} none⟩ ∧
    (explain (one β)).stopG = stop ∧ Valid (one β) (explain (one β)) := by
  refine ⟨?_,rfl,complete _⟩
  change liveRun (one β) (one β).β (one β).draw = _
  rw [liveRun_eq _ (firstLive β)]
  exact congrArg (Except.mapError Sum.inr) (SelectionBoundedChoice.Example.at42 β stop lower)
theorem choosesC :
    liveRun (two β) β none = .ok ⟨24,24,.chosen (SelectionDecision.key C SelectionBenefitUnrealised.Example.keys 0)
      {0} {SelectionDecision.key C SelectionBenefitUnrealised.Example.keys 0} none⟩ := by
  change liveRun (two β) (two β).β (two β).draw = _
  rw [liveRun_eq _ (secondLive β)]
  exact congrArg (Except.mapError Sum.inr) (SelectionBoundedChoice.Example.at24 β stop lower)
def zero := first β 0
theorem control : ¬ Live (zero β) ∧ SelectionExplanation.run (zero β) = .ok ⟨42,42,.stopEpoch⟩ := by
  have hp : 0 < stop := Real.log_pos (by norm_num)
  constructor
  · intro h
    exact hp.ne (Option.some.inj (h.1.symm.trans (value _)))
  · have no : ¬ ∃ i, SelectionDecision.eligible A 0 i := by
      rintro ⟨i,_,g,hg,lt⟩
      have ei : i = 0 := Subsingleton.elim _ _
      subst i
      rw [SelectionBenefitRequired.Example.scoreNow.2] at hg
      cases hg
      exact lt.not_ge (by
        change 0 ≤ riskTwo (3/5) (11/23) (1/23) - 1/4
        unfold riskTwo
        linarith [(SelectionMissionScore.tangent (3/5) (11/23) (by norm_num) (by norm_num)).1,
          (SelectionMissionScore.tangent (1-3/5) (1/23) (by norm_num) (by norm_num)).1])
    rw [SelectionExplanation.run, Bounded.sameWithin _ _ _ _ _ _ _ _ _ (show cost (zero β) ≤ (zero β).budget from SelectionBenefitRequired.Example.cost.le)]
    rw [show work (zero β).d (SelectionMissionField.facts (ledger (zero β))) (SelectionMissionField.field (ledger (zero β))) = 42 from SelectionBenefitRequired.Example.cost]
    have d : SelectionDecision.run A SelectionBenefitRequired.Example.keys (Habit.uniform _) β 0 none =
        .ok .stopEpoch := by
      rw [SelectionDecision.run, dif_neg (by decide),dif_pos SelectionExplanation.Example.valid,
        SelectionDecision.decide,if_neg (by exact List.cons_ne_nil _ _),if_pos no]
    rw [show SelectionDecision.run (zero β).full.menu (zero β).full.keys (zero β).E (zero β).β
      (zero β).stopG (zero β).draw = .ok .stopEpoch from d]
    rfl
def certain : Menu 1 (SelectionMissionEvidence.Lookup String) :=
  { A with reading := fun _ => some (SelectionMissionScore.belief 1 zero_le_one le_rfl) }
theorem aboveStop : pick certain 0 = some 1 ∧ stopValue certain.facts 1 certain.C = some stop ∧
    score certain 0 = some (.ok (Real.log 23 - 1/4)) ∧ stop < Real.log 23 - 1/4 := by
  refine ⟨rfl,value A.facts,?_,?_⟩
  · unfold score row
    rw [SelectionCascadeScores.certainPolicy _ _ _ _ _ _ _ _ _ _ (by intros; rfl)]
    change some (SelectionBenefitScore.benefitScore SelectionBenefitScore.policy {SelectionToken.ready}
      (belowMass (SelectionMissionScore.belief 1 zero_le_one le_rfl)) _ _ .focused 1 pref) = _
    rw [SelectionBenefitScore.score]
    norm_num [belowMass,SelectionMissionScore.capability,riskTwo]
  · have l := Real.log_le_sub_one_of_pos (by norm_num : 0 < (3 : ℝ)⁻¹)
    rw [Real.log_inv] at l
    unfold stop
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith
end Example
end
end DarkTower.WarMachine.SelectionLiveInputs
