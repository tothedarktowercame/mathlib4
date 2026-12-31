import DarkTower.WarMachine.SelectionRankEvidence

/-!
Each retained pattern contributes its ordered list of steps. A missing pattern
mapping still refuses by unit. An empty list leaves the field alone but keeps
its pattern for scoring. The budget, explanation record, canonical field
order, missing ranks, field reading and Q11 wording remain open.
-/
namespace DarkTower.WarMachine.SelectionStepLists
open CascadeSpec SelectionGOverCascades SelectionPolicyConstruction
open SelectionRankEvidence
open R20Step (Candidate Target SelectionStep cascadePick)
noncomputable section

structure StepCode (L : Library) where
  order : List PatternId
  unique : order.Nodup
  covers : order.toFinset = L
  pattern : PatternId → Option SelectionPattern
  steps : SelectionPattern → List SelectionStep

variable {L : Library} (d : StepCode L) (c : Cascade L)

/-- Only the order and pattern mapping of this projection are used. -/
def base : Code L := ⟨d.order, d.unique, d.covers, d.pattern, fun _ => .readyGate⟩
def compile : Except (CompileFailure L) SelectionPolicy :=
  (SelectionPolicyConstruction.compile (base d) c).map fun p =>
    ⟨p.patterns, p.patterns.flatMap d.steps⟩

def lift (a : Code L) : StepCode L :=
  ⟨a.order, a.unique, a.covers, a.pattern, fun p => [a.step p]⟩

theorem agrees (a : Code L) :
    compile (lift a) c = SelectionPolicyConstruction.compile a c := by
  unfold compile SelectionPolicyConstruction.compile
  simp only [base, lift, patterns]
  split <;> simp [Except.map, List.map_eq_flatMap]

theorem missingUnit (u : CascadeSpec.Unit L) (hu : u ∈ c.units)
    (miss : d.pattern u.pattern = none) :
    ∃ v ∈ c.units, d.pattern v.pattern = none ∧ compile d c = .error (.unmapped v) := by
  obtain ⟨v, hv, e, eq⟩ := SelectionPolicyConstruction.missingUnit (base d) c u hu miss
  exact ⟨v, hv, e, by rw [compile, eq]; rfl⟩

variable {p : SelectionPolicy} (h : compile d c = .ok p)
include h
theorem ordered : p.patterns = patterns (base d) c ∧ p.steps = p.patterns.flatMap d.steps := by
  cases eq : SelectionPolicyConstruction.compile (base d) c <;> rw [compile, eq] at h <;> cases h
  exact ⟨(SelectionPolicyConstruction.ordered _ _ eq).1, rfl⟩

theorem nodup : p.patterns.Nodup := by
  rw [(ordered d c h).1]; exact List.nodup_dedup _

theorem size : p.patterns.length ≤ L.card := by
  cases eq : SelectionPolicyConstruction.compile (base d) c <;> rw [compile, eq] at h <;> cases h
  exact (SelectionPolicyConstruction.size (base d) c eq : _ ≤ L.card)

theorem stepCount : p.steps.length = (p.patterns.map (fun x => (d.steps x).length)).sum := by
  rw [(ordered d c h).2, List.length_flatMap]

omit h
def gate (f : Target → R20Step.GiraffeFacts) : SelectionStep :=
  .gate fun a => decide ((f a.target).status = .undetermined)
def findOut (f : Target → R20Step.GiraffeFacts) (r : Rank) : List SelectionStep :=
  [gate f, rankStep r]

namespace Example
open SelectionBenefitScore SelectionToken SelectionR1 CTauClassPreference
open CascadeEFE CascadeCoApplyG CascadeCoApplyGNovelty PatternThetaNovelty
open Proof2.ContainmentOrder Proof2.CoApplicationKernel Holes SelectionGOverChains

abbrev lib : Library := {0}
def unit : CascadeSpec.Unit lib := ⟨0, 0, by decide, none⟩
def single : CascadeSpec.Cascade lib :=
  ⟨{unit}, by simp, ∅, ∅, fun u _ => u.inLibrary, by simp, by simp, fun _ => 0, by simp⟩
def field : List Candidate := [⟨1, 1⟩, ⟨2, 1⟩, ⟨3, 1⟩]
def status (t : Target) : R20Step.GiraffeFacts :=
  ⟨if t = 3 then .ready else .undetermined, 0, 0⟩
def ranks (swap : Bool) : Rank := fun t => if t = 3 then 0 else if decide (t = 1) == swap then 1 else 2
def old : Code lib := ⟨[0], by decide, by decide, fun _ => some .findOutBeforeBuilding, fun _ => gate status⟩
def coding (b : Bool) : StepCode lib :=
  { lift old with steps := fun x => if x = .findOutBeforeBuilding then findOut status (ranks b) else [old.step x] }
def policy (b : Bool) : SelectionPolicy := ⟨[.findOutBeforeBuilding], findOut status (ranks b)⟩

theorem built (b : Bool) : compile (coding b) single = .ok (policy b) := by
  simp [compile, SelectionPolicyConstruction.compile, patterns, base, coding, lift, old, single, unit, policy, Except.map]

theorem picks :
    cascadePick (policy false).steps status field = some ⟨2, 1⟩ ∧
    cascadePick (policy true).steps status field = some ⟨1, 1⟩ ∧
    compile (lift old) single = .ok ⟨[.findOutBeforeBuilding], [gate status]⟩ ∧
    cascadePick [gate status] status field = some ⟨1, 1⟩ := by
  have h : compile (lift old) single = .ok ⟨[.findOutBeforeBuilding], [gate status]⟩ := by
    rw [agrees]; simp [SelectionPolicyConstruction.compile, patterns, old, single, unit]
  refine ⟨?_, ?_, h, ?_⟩ <;> norm_num [policy, findOut, rankStep, ranks, gate, status, field, cascadePick,
    R20Step.applySelectionCascade, R20Step.applySelectionStep, List.orderedInsert, List.insertionSort, List.filter,
    show R20Step.ReadinessStatus.ready ≠ .undetermined by decide]

def facts (t : Target) : SelectionFacts := ⟨status t, false, false, false, false⟩
theorem score (b : Bool) :
    SelectionCascadeScores.scorePolicy (policy b) field facts (fun _ => none) (fun _ : Bool => none)
      2 R20Step.outerExampleRelation 1 pref =
      (some (if b then 1 else 2), some (.ok (Real.log (23/3) - 1/4))) := by
  classical
  let p := policy b
  have hp : cascadePick p.steps (fun t => (facts t).giraffe) field =
      some ⟨if b then 1 else 2, 1⟩ := by cases b; exact picks.1; exact picks.2.1
  let e := pickEnding 2 R20Step.outerExampleRelation (some ⟨if b then 1 else 2, 1⟩)
  have ht : initialTokens (facts (if b then 1 else 2)) = {undetermined} := by cases b <;> decide
  rw [SelectionCascadeScores.defaultPolicy]
  dsimp only [p] at hp
  rw [hp]; simp only [Option.map_some, Option.bind_some, Option.elim, ht]
  congr 2
  let a := benefitCandidate p {undetermined} 1 zero_le_one le_rfl e
  have ac : acyclicDescent (containmentOrder (pat p)) := fun i =>
    not_reach_of_none i (fun j h => h.1 (by fin_cases i; fin_cases j; rfl)) i
  have fr : enabledFrontier (pat p) (containmentOrder (pat p)) {undetermined} = Finset.univ := by
    ext i
    simp only [enabledFrontier, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact ⟨by fin_cases i; simp [pat, p, policy, interpret, mkPattern, CascadeTransition.guard],
      fun j _ => not_reach_of_none i (fun k h => h.1 (by fin_cases i; fin_cases k; rfl)) j⟩
  have adm : ∀ t : Fin 1, PreferenceRiskSeparation.riskAdmissible
      (push (prediction a.initial (coKernel (pat p)) (t.val + 1)) a.observation) (pref t) :=
    fun t _ d _ _ => by fin_cases t; exact positive d
  have amb (x : ProbabilityKernel _root_.Unit (Finset SelectionToken)) : CascadeEFE.ambiguity x a.observation = 0 := by
    have hz (s) : entropy (a.observation.mass s) = 0 := by
      unfold entropy; rw [Finset.sum_eq_zero, neg_zero]
      exact fun d _ => by simp only [a, benefitCandidate, finiteKernel]; split <;> simp
    simp [CascadeEFE.ambiguity, hz]
  change (match (if _ : acyclicDescent (containmentOrder (pat p)) then
      scoreWithKernel a.initial a.observation (coKernel (pat p)) 1 pref
    else Except.error .cyclicContainment) with
    | .error d => Except.error d
    | .ok g => Except.ok (g - totalNovelty (pat p) a.counts a.initial 1)) = _
  rw [dif_pos ac, scoreWithKernel, dif_pos adm]
  simp only [totalG, totalNovelty, Fin.sum_univ_one, stepG, risk, amb, add_zero]
  congr 1; apply congrArg₂ (· - ·)
  · change (∑ d, klTerm (outcome p {undetermined} 1 zero_le_one le_rfl e d) ((pref 0).mass () d)) = _
    unfold outcome; simp_rw [predict]
    rw [show (Finset.univ : Finset EndingClass) = {.focused, .related, .unrelated, .stopTheLine, .notYetEvaluated} by decide]
    have hc : canBegin ∉ coStep (pat p) {undetermined} := by simp [coStep, pat, p, policy, interpret, mkPattern]
    simp only [predEnding, initialR1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num [observedClassR1, hc, show canBegin ≠ benefitBelow by decide,
      pref, classKernel, classPreference, terminalPreference, klTerm]
  · simp only [a, expectedNovelty, prediction, benefitCandidate, finiteKernel, initialR1, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [SelectionBenefitScore.frontier, fr]
    simp [novelty_11, p, policy]

theorem empty :
    compile { coding false with steps := fun _ => [] } single = .ok ⟨[.findOutBeforeBuilding], []⟩ ∧
    SelectionCascadeScores.scorePolicy ⟨[.findOutBeforeBuilding], []⟩ field facts
      (fun _ => none) (fun _ : Bool => none) 2 R20Step.outerExampleRelation 1 pref =
      (some 1, some (.ok (Real.log (23/3) - 1/4))) := by
  constructor
  · simp [compile, SelectionPolicyConstruction.compile, patterns, base, coding, lift, old, single, unit, Except.map]
  · have h := score true
    rw [SelectionCascadeScores.defaultPolicy] at h
    rw [show cascadePick (policy true).steps (fun t => (facts t).giraffe) field = some ⟨1, 1⟩ from picks.2.1] at h
    rw [SelectionCascadeScores.defaultPolicy]
    exact h
end Example
end
end DarkTower.WarMachine.SelectionStepLists
