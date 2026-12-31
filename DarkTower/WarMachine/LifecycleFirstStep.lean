import DarkTower.WarMachine.LifecycleStart
import DarkTower.WarMachine.LifecycleTurnEFE
import DarkTower.WarMachine.LifecycleHoleAttemptCost
import DarkTower.AIF.ScaledLikelihood

/-!
The plan can type an open row before any square fits. The actions index the
existing one-step lifecycle trial. Typing uses its attempt channel, stopping
its no-reading channel. Handover provisionally uses the attempt forecast too.
The proposal and independent judgment enter only when recording the step.
-/
namespace DarkTower.WarMachine.LifecycleFirstStep
open DarkTower.AIF PolicyRollout PolicyHorizon PolicyPrecision
open LifecycleStart LifecycleHole LifecycleHoleRows LifecycleHoleWork LifecycleTurn
open LifecycleTurnModel LifecycleTurnEFE LifecycleHoleAttemptCost
noncomputable section

structure Defaults where
  instrument : Instrument
  cost : CostMass
  preference : DeclaredPreference
  threshold : ResolutionThreshold
  adequacy : ℚ
  lo : 0 ≤ adequacy
  hi : adequacy ≤ 1

def Defaults.provisional : Defaults :=
  ⟨LifecycleTurn.Examples.instrument (9/10) (by norm_num) (by norm_num), lowPoint,
    ⟨"joe", fun _ => LifecycleHoleChoice.pref,
      fun _ o => (LifecycleHoleChoice.prefPos o).le⟩,
    LifecycleTurn.Examples.threshold, 1/2, by norm_num, by norm_num⟩

/-- The assembly and all the part statements receive one adequacy forecast.
This provisional value is to be learned from reviewed splits. In the
two-fact example 1/2 lets a split win after refusal, while 1/8 does not. -/
def Defaults.proposalAdequacy : ℚ := 1/2

open Defaults (provisional)

inductive Action where
  | typeHole (i : LifecycleHole.HoleId)
  | handOver
  | stop
  deriving DecidableEq

/-- CanWork ignores proposal text. The empty string here tests eligibility only. -/
def actions (m : State) : Finset Action := by
  classical
  exact insert .stop (m.rows.flatMap fun r =>
    (if CanWork m.rows r (.typeHole r.hole.id "") then [Action.typeHole r.hole.id] else []) ++
    (if r.scope = .inScope ∧ ∃ q, r.hole.typing = .typed q then [Action.handOver] else [])).toFinset

abbrev AvailableAction (m : State) := ↥(actions m)

def channel : Action → SliceAction
  | .stop => .returnToOperator
  | _ => .attempt

def base (d : Defaults) :=
  LifecycleTurnModel.trial d.instrument d.cost.mass d.cost.mass d.cost.nonneg d.cost.sum_one
    d.cost.nonneg d.cost.sum_one d.adequacy d.lo d.hi d.preference

def firstStep (m : State) : Trial SliceState SliceObservation (AvailableAction m) 1 :=
  let t := base provisional
  let M := t.gen.model
  { gen := ⟨{ B := fun a => M.B (channel a.val)
              B_nonneg := fun a => M.B_nonneg (channel a.val)
              B_rowsum := fun a => M.B_rowsum (channel a.val)
              A := M.A, A_nonneg := M.A_nonneg, A_colsum := M.A_colsum
              q₀ := M.q₀, q₀_nonneg := M.q₀_nonneg, q₀_sum := M.q₀_sum },
            t.gen.C, Habit.uniform _⟩
    betaPrior := t.betaPrior
    horizon_pos := t.horizon_pos }

theorem first_actions (x : StartInput) :
    actions (start x) = {.typeHole "initial", .stop} := by
  simp [actions, start, row, CanWork, Available]
  exact Finset.pair_comm _ _

def typing (x : StartInput) : AvailableAction (start x) :=
  ⟨.typeHole "initial", by simp [first_actions]⟩

def stop (x : StartInput) : AvailableAction (start x) :=
  ⟨.stop, by simp [first_actions]⟩

def obs := initialObservations .low
def G (m : State) (a : AvailableAction m) :=
  (firstStep m).expectedFreeEnergy obs (fun _ => a) 0

theorem projection (m : State) (a : AvailableAction m) :
    G m a = (base provisional).expectedFreeEnergy obs (fun _ => channel a.val) 0 := by
  unfold G Trial.expectedFreeEnergy
  have eq : (firstStep m).beliefUnder obs (fun _ => a) 0 =
      (base provisional).beliefUnder obs (fun _ => channel a.val) 0 := rfl
  rw [eq]
  cases (base provisional).beliefUnder obs (fun _ => channel a.val) 0
  · rfl
  · simp [DarkTower.AIF.expectedFreeEnergy, horizonEFE_one, stepTerm, Trial.noveltyFrom,
      Trial.noveltyStep, firstStep, stepRisk, stepAmbiguity, predictedOutcome, rolloutState,
      policySeq, restOfPolicy, planningModel, rowEntropy, base, LifecycleTurnModel.trial]

def typeG : ℝ := Real.log (33/2) - 3/2 * Real.log 2 - (9/10 * Real.log (9/10) + 1/10 * Real.log (1/10))
def stopG : ℝ := Real.log (33/2)

private theorem states : (Finset.univ : Finset SliceState) =
    {(.holds,.probed),(.holds,.notProbed),(.fails,.probed),(.fails,.notProbed)} := by decide
private theorem verdicts : (Finset.univ : Finset (Option ObservationValue)) =
    {none, some .passingWitness, some .recordedMismatch} := by decide
private theorem costs : (Finset.univ : Finset CostBucket) = {.low,.medium,.high,.overBudget} := by decide

theorem scores (x : StartInput) :
    G (start x) (typing x) = ↑typeG ∧ G (start x) (stop x) = ↑stopG := by
  rw [projection, projection]
  change (base provisional).expectedFreeEnergy obs attemptPolicy 0 = _ ∧
    (base provisional).expectedFreeEnergy obs returnPolicy 0 = _
  unfold base obs
  rw [attempt_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional, lowPoint]),
    return_expectedFreeEnergy _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num [provisional, lowPoint])]
  simp only [attempt_stepAmbiguity_closed, return_stepAmbiguity_eq_costEntropy,
    stepRisk, attempt_predictedOutcome, return_predictedOutcome]
  constructor <;> rw [if_neg (by rintro ⟨o, _, h⟩; exact (LifecycleHoleChoice.prefPos o).ne' h)] <;>
    simp (disch := decide) [typeG, stopG, attemptPrediction, returnPrediction, massEntropy,
      M, forwardModel, rowEntropy, LifecycleTurnModel.likelihood, adapterLikelihood,
      instrumentLikelihood, provisional, lowPoint, LifecycleTurn.Examples.instrument,
      LifecycleHoleChoice.pref_eq, LifecycleHoleAttemptModel.provisionalPreference,
      LifecycleHoleAttemptModel.passWeight, LifecycleHoleAttemptModel.failedWeight, LifecycleHoleAttemptModel.expensiveFactor,
      Fintype.sum_prod_type, Finset.sum_insert, states, verdicts, costs]
  norm_num
  norm_cast
  rw [show (33:ℝ)/16 = (33/2)/2^3 by norm_num, Real.log_div (by norm_num) (by norm_num),
    Real.log_pow, Real.log_div (show (1:ℝ) ≠ 0 by norm_num) (show (10:ℝ) ≠ 0 by norm_num), Real.log_one]
  norm_num
  linarith

theorem free (m : State) (p : Policy (AvailableAction m) 1) :
    (firstStep m).freeEnergy obs p 0 = 0 := by
  let t := base provisional
  have hb : (firstStep m).beliefUnder obs p 0 = some (initialBeliefAsBelief t.gen.model) :=
    step_zero_belief_eq_initial _ _ _ provisional.cost.nonneg provisional.cost.sum_one
      provisional.cost.nonneg provisional.cost.sum_one _ provisional.lo provisional.hi provisional.preference .low (by norm_num [provisional, lowPoint])
  change (firstStep m).stepFreeEnergy obs p 0 = 0
  rw [Trial.stepFreeEnergy_zero _ _ _ hb]
  simp (disch := decide) [ExactBeliefTrajectory.observationProbability,
    ExactBeliefTrajectory.predictedState, noTransition, obs,
    initialObservations, firstStep, base, LifecycleTurnModel.trial, generativeModel, forwardModel,
    LifecycleTurnModel.likelihood, adapterLikelihood, LifecycleTurnModel.initial, provisional, lowPoint,
    states]

theorem casesAtStart (x : StartInput) (a : AvailableAction (start x)) :
    a = typing x ∨ a = stop x := by
  simpa [Subtype.ext_iff, typing, stop, first_actions] using a.property

theorem policyG (m : State) (p : Policy (AvailableAction m) 1) :
    (firstStep m).expectedFreeEnergy obs p 0 = G m (p 0) := by
  congr 1
  funext i
  fin_cases i
  rfl

theorem first_defined (x : StartInput) :
    (∑ p, ((firstStep (start x)).policyPosterior obs (firstStep (start x)).betaPrior 0 p).toReal) = 1 ∧
    G (start x) (typing x) = ↑typeG ∧ G (start x) (stop x) = ↑stopG := by
  refine ⟨?_, scores x⟩
  apply PrecisionExists.sum_toReal_posterior
  · intro p; rw [free]; simp
  · intro p
    rw [policyG]
    rcases casesAtStart x (p 0) with h' | h'
    all_goals simp [h', (scores x).1, (scores x).2]
  · refine ⟨fun _ => typing x, ?_⟩
    rw [PrecisionExists.weightOf_ne_zero_iff, free]
    change 1 ≠ (0:ℝ) ∧ (0:EReal) ≠ ⊤ ∧ G _ (typing x) ≠ ⊤
    rw [(scores x).1]
    simp

theorem order : typeG < stopG := by
  unfold typeG stopG
  have bound (z : ℝ) (hz : 0 < z) : -z * Real.log z ≤ 1 - z := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hz)) hz.le
    rw [Real.log_div one_ne_zero hz.ne', Real.log_one, mul_sub z (1/z), mul_one_div, div_self hz.ne'] at h
    linarith
  linarith [bound (9/10) (by norm_num), bound (1/10) (by norm_num), Real.log_two_gt_d9]

theorem first_types (x : StartInput) : G (start x) (typing x) < G (start x) (stop x) := by
  rw [(scores x).1, (scores x).2, EReal.coe_lt_coe_iff]
  exact order

def mass (m : State) (a : AvailableAction m) :=
  (firstStep m).actionMass obs (firstStep m).betaPrior 0 Nat.one_pos a

theorem selected (x : StartInput) :
    (firstStep (start x)).Selects obs (firstStep (start x)).betaPrior 0 Nat.one_pos (typing x) ∧
    mass (start x) (stop x) < mass (start x) (typing x) := by
  let m := start x
  let t := firstStep m
  let w (p : Policy (AvailableAction m) 1) :=
    extendedPolicyWeight t.betaPrior t.gen.E (fun _ => 0) (fun p => G m (p 0)) p
  have eq (a : AvailableAction m) : mass m a = w (fun _ => a) / ∑ p, w p := by
    unfold mass Trial.actionMass
    rw [Finset.sum_eq_single (fun _ => a)]
    · simp only [if_true, Trial.policyPosterior, extendedPolicyPosterior, free]
      simp only [w, t, m, policyG]
    · intro p _ hp
      apply if_neg
      intro h
      exact hp (by funext i; fin_cases i; exact h)
    · simp
  have hw (p : Policy (AvailableAction m) 1) : w p = EReal.exp (-G m (p 0)) := by
    simp [w, t, firstStep, base, LifecycleTurnModel.trial, Habit.uniform, extendedPolicyWeight,
      policyPrecision]
  have lt : mass m (stop x) < mass m (typing x) := by
    rw [eq, eq]
    apply ENNReal.div_lt_div_right
    · exact (lt_of_lt_of_le (by rw [hw, (scores x).1]; simp [← EReal.coe_neg, EReal.exp_coe, Real.exp_pos])
        (Finset.single_le_sum (f := w) (fun _ _ => zero_le) (Finset.mem_univ (fun _ => typing x)))).ne'
    · apply ENNReal.sum_ne_top.mpr
      intro p _
      rw [hw]
      rcases casesAtStart x (p 0) with h | h
      · rw [h, (scores x).1]; simp [← EReal.coe_neg, EReal.exp_coe]
      · rw [h, (scores x).2]; simp [← EReal.coe_neg, EReal.exp_coe]
    · rw [hw, hw, (scores x).1, (scores x).2, ← EReal.coe_neg, ← EReal.coe_neg,
        EReal.exp_coe, EReal.exp_coe]
      exact ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _) |>.mpr
        (Real.exp_lt_exp.mpr (neg_lt_neg (order)))
  refine ⟨?_, lt⟩
  intro a
  rcases casesAtStart x a with h | h
  · rw [h]
  · rw [h]; exact lt.le

def entry (x : StartInput) (o : TypingObservation) : TypingBreadcrumb :=
  ⟨(row x).hole, o, provisional.adequacy,
    if o.verdict = .adequate then provisional.instrument.reliability.probability
    else 1 - provisional.instrument.reliability.probability, provisional.threshold,
    if o.verdict = .adequate then { (row x).hole with typing := .typed o.proposal } else (row x).hole⟩

theorem judged (x : StartInput) (o : TypingObservation) (h : o.ValidFor (row x).hole)
    (hi : o.evidence.instrument = provisional.instrument) : (entry x o).Valid := by
  refine ⟨h, by simp [entry, row], ?_, ?_⟩
  all_goals
    cases hv : o.verdict <;>
      norm_num [entry, hv, show TypingVerdict.inadequate ≠ .adequate by decide,
        provisional, hi, TypingBeliefUpdate, typingLikelihood,
        TypingTruth.asClaimTruth, TypingVerdict.asObservationValue, instrumentLikelihood,
        bayesClaim, LifecycleTurn.Examples.instrument, LifecycleTurn.Examples.threshold]

def record (x : StartInput) (o : TypingObservation) (_valid : (entry x o).Valid) : State × List TypingBreadcrumb :=
  ({ start x with rows := [{ row x with hole := (entry x o).after }] }, [entry x o])

theorem strict (x : StartInput) (o : TypingObservation) (valid : (entry x o).Valid) :
    StrictStep (.typeHole "initial" o.proposal) (row x).hole (entry x o).after (some (entry x o)) :=
  ⟨HoleStep.typing _ valid, fun _ _ _ => rfl⟩

theorem typed_then (x : StartInput) (o : TypingObservation) (valid : (entry x o).Valid)
    (h : o.verdict = .adequate) :
    let m := (record x o valid).1
    m.rows = [{ row x with hole := { (row x).hole with typing := .typed o.proposal } }] ∧
    actions m = {.handOver, .stop} ∧
    (record x o valid).2 = [entry x o] ∧
    LifecyclePlanBoundary.report (fun _ : Unit => m) () ∅ = .«partial» {"initial"} := by
  simp [record, entry, h, start, row, actions, CanWork, Available, LifecyclePlanBoundary.report,
    LifecyclePlanBoundary.missing]
  exact Finset.pair_comm _ _

theorem rejected_then (x : StartInput) (o : TypingObservation) (valid : (entry x o).Valid)
    (h : o.verdict = .inadequate) :
    (record x o valid).1 = start x ∧ actions (record x o valid).1 = {.typeHole "initial", .stop} ∧
    (record x o valid).2 = [entry x o] := by
  have eq : (record x o valid).1 = start x := by simp [record, entry, h, start]
  exact ⟨eq, eq.symm ▸ first_actions x, rfl⟩

theorem no_absent_input (saved : Option State) (x : StartInput) :
    Nonempty (Trial SliceState SliceObservation (AvailableAction (LifecycleStart.initial saved x)) 1) ∧
    (startingHole Example.unnamed).2 = .nameBenefit ∧
    (typing Example.unnamed).val = .typeHole "initial" ∧
    (firstStep (start Example.unnamed)).Selects obs (firstStep (start Example.unnamed)).betaPrior
      0 Nat.one_pos (typing Example.unnamed) :=
  ⟨⟨firstStep _⟩, rfl, rfl, (selected _).1⟩

/-- Both verdicts use the same independent reader on each of the three starts. -/
def exampleVerdict (v : TypingVerdict) : TypingObservation :=
  ⟨"proposal", v, { LifecycleTurn.Examples.obs (9/10) (by norm_num) (by norm_num) with
    holeId := "initial", value := v.asObservationValue }, some ("proposal","proposal-v1")⟩

theorem exampleValid (x : StartInput) (v : TypingVerdict) : (entry x (exampleVerdict v)).Valid :=
  judged x _ ⟨by simp [JudgeIndependent, exampleVerdict, LifecycleTurn.Examples.obs], rfl, rfl, rfl⟩ rfl

theorem fixtures : ∀ x ∈ [Example.single, Example.several, Example.unnamed],
    actions (start x) = {.typeHole "initial", .stop} ∧
    (∑ p, ((firstStep (start x)).policyPosterior obs (firstStep (start x)).betaPrior 0 p).toReal) = 1 ∧
    G (start x) (typing x) = ↑typeG ∧ G (start x) (stop x) = ↑stopG ∧
    G (start x) (typing x) < G (start x) (stop x) ∧
    (firstStep (start x)).Selects obs (firstStep (start x)).betaPrior 0 Nat.one_pos (typing x) ∧
    (entry x (exampleVerdict .adequate)).Valid ∧ (entry x (exampleVerdict .inadequate)).Valid ∧
    actions (record x (exampleVerdict .adequate) (exampleValid x _)).1 = {.handOver, .stop} ∧
    (record x (exampleVerdict .inadequate) (exampleValid x _)).1 = start x ∧
    (record x (exampleVerdict .inadequate) (exampleValid x _)).2.length = 1 := by
  intro x _
  exact ⟨first_actions x, (first_defined x).1, (scores x).1, (scores x).2,
    first_types x, (selected x).1, exampleValid x _, exampleValid x _,
    (typed_then x _ (exampleValid x _) rfl).2.1,
    (rejected_then x _ (exampleValid x _) rfl).1, rfl⟩

end
end DarkTower.WarMachine.LifecycleFirstStep
