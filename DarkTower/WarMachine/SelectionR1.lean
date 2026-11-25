import DarkTower.WarMachine.SelectionGOverCascades
import DarkTower.WarMachine.R1ThreeAxes
import DarkTower.WarMachine.CascadeInertToken

/-!
# Selection reads R1 (evidence bar E4)

Joe, 2026-11-25: R1 must be "used by the WM". Selection's canonical G starts from a point
mass on the pick's facts (`SelectionGOverCascades.selectionCandidate`, `initial := point`),
so no belief about benefits reaches it. Joe, 2026-11-25 04:25: "if I'm going to select
something, it will be because it could make these sentences true". A pick whose linked
benefit already has its CAPABILITY cannot make the benefit's availability sentence true.

This module states the change:

* a token `benefitBelow` ("the pick's linked benefit is below CAPABILITY"), which no
  task-selection pattern consumes, forbids or produces (`interpret_ignores_benefitBelow`),
  so the patterns' trajectory carries its mass unchanged;
* the initial belief puts mass `q` on the pick's facts with `benefitBelow` and `1 − q`
  on the facts without it, where `q = 1 − availMarginal b .capability` is read off R1
  (`belowMass`);
* the observation: once the pick can begin, a pick whose benefit is below CAPABILITY ends
  in its own class (relation to focus); one whose benefit already has it ends `unrelated`.

Consequences proved: the predicted ending is `q` on the pick's class and `1 − q` on
`unrelated` (`predEnding_class`, `predEnding_unrelated`); against a preference that ranks
the class above `unrelated`, a belief certain the benefit is below CAPABILITY has lower
risk than one certain it is not (`risk_certain_below_lt`), so changing R1 changes G. A
pick with no linked benefit keeps the point mass (q = 1 gives today's observation;
`predEnding_class_q_one`).

The step lemma is proved (`benefitBelow_inert_all` with `CascadeInertToken`): the patterns
carry each branch of the mixture separately, so the predicted ending at every step is the
mixture of the branches' endings. Not proved here: the resulting ordering of the summed
`cascadeGrainG` (risk per step plus ambiguity and novelty) as a single theorem.
-/

namespace DarkTower.WarMachine.SelectionR1

open DarkTower.WarMachine
open SelectionGOverCascades SelectionToken
open CTauClassPreference
open R1ThreeAxes

noncomputable section

/-- No task-selection pattern reads or writes `benefitBelow`. -/
theorem interpret_ignores_benefitBelow (p : SelectionPattern) :
    benefitBelow ∉ (interpret p).consumes ∧ benefitBelow ∉ (interpret p).forbids ∧
      benefitBelow ∉ (interpret p).produces := by
  cases p <;> simp [interpret, mkPattern]

/-- So `benefitBelow` is inert for every task-selection pattern, and by
`CascadeInertToken` the cascade kernel moves the R1 mixture's two branches separately at
every step: with the token, exactly as without it plus the token
(`cascadeKernel_insert_insert`); no mass crosses between them
(`cascadeKernel_insert_lost`, `cascadeKernel_gain`). -/
theorem benefitBelow_inert (p : SelectionPattern) :
    CascadeInertToken.Inert benefitBelow (interpret p) :=
  interpret_ignores_benefitBelow p

theorem benefitBelow_inert_all (ps : List SelectionPattern) :
    ∀ q ∈ ps.map interpret, CascadeInertToken.Inert benefitBelow q := by
  intro q hq
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hq
  exact benefitBelow_inert p

/-- The mass R1 puts below CAPABILITY. -/
def belowMass (b : Belief BenefitState) : ℝ := 1 - availMarginal b .capability

theorem availMarginal_nonneg (b : Belief BenefitState) (a : Avail) : 0 ≤ availMarginal b a := by
  unfold availMarginal
  exact Finset.sum_nonneg (fun s _ => by split_ifs <;> simp [b.nonneg s])

theorem availMarginal_le_one (b : Belief BenefitState) (a : Avail) : availMarginal b a ≤ 1 := by
  have h := availMarginal_sum b
  have hle : availMarginal b a ≤ ∑ a', availMarginal b a' :=
    Finset.single_le_sum (fun a' _ => availMarginal_nonneg b a') (Finset.mem_univ a)
  linarith

theorem belowMass_mem (b : Belief BenefitState) : 0 ≤ belowMass b ∧ belowMass b ≤ 1 := by
  unfold belowMass
  constructor <;> linarith [availMarginal_nonneg b .capability, availMarginal_le_one b .capability]

/-- The initial belief: mass `q` on the facts with `benefitBelow`, `1 − q` without. -/
def initialR1 (q : ℝ) (base : Finset SelectionToken) : Finset SelectionToken → ℝ :=
  fun s => (if s = insert benefitBelow base then q else 0) + (if s = base then 1 - q else 0)

theorem initialR1_sum (q : ℝ) (base : Finset SelectionToken) :
    ∑ s, initialR1 q base s = 1 := by
  unfold initialR1
  rw [Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

/-- The observed ending: the pick's class when it can begin and its benefit is below
CAPABILITY; `unrelated` when it can begin and the benefit already has it. -/
def observedClassR1 (ending : EndingClass) (s : Finset SelectionToken) : EndingClass :=
  if canBegin ∉ s then .notYetEvaluated
  else if benefitBelow ∈ s then ending else .unrelated

/-- The predicted ending law of a belief. -/
def predEnding (bel : Finset SelectionToken → ℝ) (ending : EndingClass) (e : EndingClass) : ℝ :=
  ∑ s, bel s * (if observedClassR1 ending s = e then 1 else 0)

private theorem pred_eval (q : ℝ) (base : Finset SelectionToken) (ending e : EndingClass) :
    predEnding (initialR1 q base) ending e =
      q * (if observedClassR1 ending (insert benefitBelow base) = e then 1 else 0) +
      (1 - q) * (if observedClassR1 ending base = e then 1 else 0) := by
  unfold predEnding initialR1
  simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq']

theorem predEnding_class (q : ℝ) (base : Finset SelectionToken) (ending : EndingClass)
    (hb : benefitBelow ∉ base) (hc : canBegin ∈ base) (hne : ending ≠ .unrelated) :
    predEnding (initialR1 q base) ending ending = q := by
  rw [pred_eval q base ending ending]
  have hc' : canBegin ∈ insert benefitBelow base := Finset.mem_insert_of_mem hc
  simp [observedClassR1, hc, hc', hb, Ne.symm hne]

theorem predEnding_unrelated (q : ℝ) (base : Finset SelectionToken) (ending : EndingClass)
    (hb : benefitBelow ∉ base) (hc : canBegin ∈ base) (hne : ending ≠ .unrelated) :
    predEnding (initialR1 q base) ending .unrelated = 1 - q := by
  rw [pred_eval q base ending .unrelated]
  have hc' : canBegin ∈ insert benefitBelow base := Finset.mem_insert_of_mem hc
  simp [observedClassR1, hc, hc', hb, hne]

/-- A pick with no linked benefit (q = 1) observes its class exactly as today. -/
theorem predEnding_class_q_one (base : Finset SelectionToken) (ending : EndingClass)
    (hb : benefitBelow ∉ base) (hc : canBegin ∈ base) (hne : ending ≠ .unrelated) :
    predEnding (initialR1 1 base) ending ending = 1 :=
  predEnding_class 1 base ending hb hc hne

/-- Risk of the two-outcome predicted law against a preference `C`. -/
def riskTwo (q cClass cUnrel : ℝ) : ℝ :=
  q * Real.log (q / cClass) + (1 - q) * Real.log ((1 - q) / cUnrel)

/-- **R1 moves G.** Certain the benefit is below CAPABILITY, the risk is `−log C(class)`;
certain it is not, `−log C(unrelated)`; when the preference ranks the class above
`unrelated`, the first is strictly smaller. -/
theorem risk_certain_below_lt (cClass cUnrel : ℝ) (hu : 0 < cUnrel) (hlt : cUnrel < cClass) :
    riskTwo 1 cClass cUnrel < riskTwo 0 cClass cUnrel := by
  have hc : 0 < cClass := lt_trans hu hlt
  unfold riskTwo
  simp only [one_mul, sub_self, zero_mul, add_zero, zero_add, sub_zero, one_div]
  rw [Real.log_inv, Real.log_inv]
  linarith [Real.log_lt_log hu hlt]

/-- B17 as the JVM served it on 2026-11-25 (`GET /api/alpha/cascade-live/r1/B17`):
availability CAPABILITY 6/7, so q = 1/7. -/
theorem b17_below : (1 : ℝ) - 6 / 7 = 1 / 7 := by norm_num

end
end DarkTower.WarMachine.SelectionR1
