import DarkTower.AIF.SoftTrialRecordNothing
import DarkTower.WarMachine.LifecycleCountSliceGeneral
import DarkTower.WarMachine.LifecycleCountSliceEFE
import DarkTower.WarMachine.LifecycleCountSliceInstance
import DarkTower.WarMachine.LifecycleTurnReturnGround

/-! # Starting a count-slice click with nothing received

The first step has no likelihood or learning input. The second reads a real
cell, including `(none, cost)` when a return is unanswered. Both inputs use
`PointReceipts.vector`, as does `Concentrations.pointRunRecord`.
-/

namespace DarkTower.WarMachine.LifecycleCountSliceStart

open DarkTower.AIF DarkTower.WarMachine
open LifecycleTurn LifecycleTurnModel LifecycleCountSlice LifecycleCountSliceGeneral
open LifecycleTurnReturnGround PolicyPrecision PolicyRollout PolicyHorizon
open _root_.DarkTower.WarMachine.LifecycleCountSliceEFE
  (predictedStateKernel observationKernel stateInformation push_eq_predictedOutcome ambiguity_eq_stepAmbiguity)
open Holes ExactBeliefTrajectory
open _root_.DarkTower.WarMachine.LifecycleCountSliceInstance (policyEquiv)
open scoped BigOperators

/-- Only step 0 has no receipt; step 1 reads the supplied cell. The one-step
trial does not read the continuation of this stream. -/
def startReceipts (cell : Fin ObservationN) : ℕ → Option (Fin ObservationN)
  | 0 => none
  | _ + 1 => some cell

@[simp] theorem startReceipts_zero (cell : Fin ObservationN) : startReceipts cell 0 = none := rfl

@[simp] theorem startReceipts_one (cell : Fin ObservationN) : startReceipts cell 1 = some cell := rfl

section Trial

variable (c : SliceTables) (β : PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
variable (cell : Fin ObservationN)

local notation "X" => generalTrial c β b hb0 hb1
local notation "D₀" => initialBeliefAsBelief (GenerativeModel.model (Trial.gen X))

noncomputable def startBelief : Policy (Fin ActionN) 1 → ℕ → Option (Belief (Fin StateN)) :=
  (X).softBeliefUnder (X).gen.model.A (X).gen.model.A_nonneg (PointReceipts.vector (startReceipts cell))

noncomputable def startF : Policy (Fin ActionN) 1 → ℕ → EReal :=
  (X).softFreeEnergy (X).gen.model.A (X).gen.model.A_nonneg (PointReceipts.vector (startReceipts cell))

local notation "bel" => startBelief c β b hb0 hb1 cell
local notation "F₀" => startF c β b hb0 hb1 cell
local notation "G₀" => Trial.gFrom X bel

@[simp] theorem startBelief_zero (π : Policy (Fin ActionN) 1) : bel π 0 = some D₀ :=
  Concentrations.pointBelief_zero c β (by decide) (startReceipts cell) rfl π

/-- The model's initial distribution in the preceding equality is precisely the handed D. -/
theorem startBelief_zero_eq_handed (π : Policy (Fin ActionN) 1) :
    bel π 0 = some (HandedDown.first (handedPrior b hb0 hb1)) := by
  rw [startBelief_zero]
  rfl

@[simp] theorem startF_zero (π : Policy (Fin ActionN) 1) : F₀ π 0 = 0 := by
  unfold startF
  rw [Trial.softFreeEnergy, Trial.softStepFreeEnergy]
  have hbel := startBelief_zero c β b hb0 hb1 cell π
  unfold startBelief at hbel
  rw [hbel]
  simp only [predictedState_noTransition, PointReceipts.vector_none _ (startReceipts_zero cell)]
  have h : (fun s => softLikelihood (X).gen.model.A (fun _ => 0) s) = fun _ => 1 := by
    funext s
    simp [softLikelihood]
  rw [h]
  exact variationalFreeEnergy_one_self _

/-- G plans from the handed D, independently of which cell arrives at step 1. -/
theorem startG_zero_eq_gFrom_handed (π : Policy (Fin ActionN) 1) :
    G₀ π 0 = (X).gFrom (fun _ _ => some (HandedDown.first (handedPrior b hb0 hb1))) π 0 := by
  unfold Trial.gFrom
  rw [startBelief_zero_eq_handed]

theorem startG_zero_ne_top (π : Policy (Fin ActionN) 1) : G₀ π 0 ≠ ⊤ := by
  have hC (τ : ℕ) (hτ : τ ≤ 1) (o : Fin ObservationN) : 0 < (X).gen.C.mass τ o :=
    (Concentrations.trial_C c (hd := some (handedPrior b hb0 hb1)) β (by decide) τ hτ).1 o
  exact ((X).soft_expectedFreeEnergy_ne_top_iff policyEquiv (X).gen.model.A (X).gen.model.A_nonneg
    (PointReceipts.vector (startReceipts cell)) 0 0 hC π).mpr (by
      change (bel π 0).isSome = true
      rw [startBelief_zero]
      rfl)

theorem step_one_belief_eq_update (π : Policy (Fin ActionN) 1) :
    bel π 1 = bayesUpdate (X).gen.model ((X).gen.model.B (π 0)) ((X).gen.model.B_nonneg _)
      cell (handedPrior b hb0 hb1).first := by
  unfold startBelief
  rw [Trial.softBeliefUnder_succ _ _ _ _ _ 0 (startBelief_zero_eq_handed c β b hb0 hb1 cell π),
    PointReceipts.vector_some _ (startReceipts_one cell), softBayes_point]
  rfl

end Trial

/-- The preference kernel of any positive slice table, not only a seed. -/
noncomputable def preferenceKernel (c : SliceTables) :
    ProbabilityKernel Unit (Fin ObservationN) :=
  CascadeEFE.finiteKernel (fun _ o => c.preference.mass 1 o)
    (fun _ o => c.preference.nonneg 1 o) (fun _ => c.preference_isCanonical 1)

private theorem riskAdmissible (c : SliceTables) (q : ProbabilityKernel Unit (Fin ObservationN)) :
    PreferenceRiskSeparation.riskAdmissible q (preferenceKernel c) := by
  intro _ o _ _
  exact c.preference_pos 1 o

private theorem stepRisk_eq_cascadeRisk (c : SliceTables)
    (M : ForwardModel (Fin StateN) (Fin ObservationN) (Fin ActionN))
    (π : Policy (Fin ActionN) 1) :
    stepRisk M (policySeq Nat.one_pos π) 1 (c.preference.mass 1) =
      (CascadeEFE.risk (CascadeEFE.push (predictedStateKernel M π) (observationKernel M))
        (preferenceKernel c) (riskAdmissible c _) : EReal) := by
  unfold stepRisk CascadeEFE.risk
  rw [if_neg]
  · norm_cast
    apply Finset.sum_congr rfl
    intro o _
    rw [push_eq_predictedOutcome]
    by_cases hz : predictedOutcome M (policySeq Nat.one_pos π) 1 o = 0
    · simp [hz, CascadeEFE.klTerm]
    · have hp := lt_of_le_of_ne (predictedOutcome_nonneg M (policySeq Nat.one_pos π) 1 o) (Ne.symm hz)
      simp [hp, hz, CascadeEFE.klTerm, preferenceKernel, CascadeEFE.finiteKernel]
  · push Not
    intro o _
    exact (c.preference_pos 1 o).ne'

/-- Pragmatic cost minus state information minus novelty for general tables. -/
noncomputable def choiceScore (c : SliceTables)
    (M : ForwardModel (Fin StateN) (Fin ObservationN) (Fin ActionN))
    (π : Policy (Fin ActionN) 1) (novelty : ℝ) : ℝ :=
  CascadeEFE.pragmaticCost (CascadeEFE.push (predictedStateKernel M π) (observationKernel M))
    (preferenceKernel c) - stateInformation M π - novelty

section Choice

variable (c : SliceTables) (β : PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
variable (cell : Fin ObservationN)

local notation "X" => generalTrial c β b hb0 hb1
local notation "D₀" => HandedDown.first (handedPrior b hb0 hb1)
local notation "bel" => startBelief c β b hb0 hb1 cell
local notation "F₀" => startF c β b hb0 hb1 cell
local notation "G₀" => Trial.gFrom X bel

noncomputable def startScore (π : Policy (Fin ActionN) 1) : ℝ :=
  choiceScore c (planningModel (X).gen.model D₀) π ((X).noveltyFrom D₀ π 0 (by decide))

local notation "score" => startScore c β b hb0 hb1

theorem startG_zero_one_step (π : Policy (Fin ActionN) 1) :
    let M := planningModel (X).gen.model D₀
    G₀ π 0 = stepRisk M (policySeq Nat.one_pos π) 1 (c.preference.mass 1) +
      (stepAmbiguity M (policySeq Nat.one_pos π) 1 : EReal) -
      ((X).noveltyFrom D₀ π 0 (by decide) : EReal) := by
  rw [Trial.gFrom, startBelief_zero_eq_handed]
  simp only [Nat.zero_lt_one, dite_true]
  rw [DarkTower.AIF.expectedFreeEnergy, horizonEFE_one]
  rfl

theorem startG_zero_eq_choiceScore (π : Policy (Fin ActionN) 1) : G₀ π 0 = (score π : EReal) := by
  rw [startG_zero_one_step]
  rw [stepRisk_eq_cascadeRisk, ← ambiguity_eq_stepAmbiguity, ← EReal.coe_add]
  change ((CascadeEFE.stepG _ _ _ (riskAdmissible c _) : ℝ) : EReal) - _ = _
  rw [CascadeEFE.step_decomposition, ← EReal.coe_sub]
  rfl

theorem attempt_sub_return_startG :
    G₀ attemptPolicy 0 - G₀ returnPolicy 0 = ((score attemptPolicy - score returnPolicy : ℝ) : EReal) := by
  rw [startG_zero_eq_choiceScore, startG_zero_eq_choiceScore, EReal.coe_sub]

theorem attempt_startG_lt_of_score (h : score attemptPolicy < score returnPolicy) :
    G₀ attemptPolicy 0 < G₀ returnPolicy 0 := by
  rw [startG_zero_eq_choiceScore, startG_zero_eq_choiceScore, EReal.coe_lt_coe_iff]
  exact h

theorem return_startG_lt_of_score (h : score returnPolicy < score attemptPolicy) :
    G₀ returnPolicy 0 < G₀ attemptPolicy 0 := by
  rw [startG_zero_eq_choiceScore, startG_zero_eq_choiceScore, EReal.coe_lt_coe_iff]
  exact h

theorem posteriorFrom_zero_eq_priorFrom (γ : PolicyTemperature) (π : Policy (Fin ActionN) 1) :
    (X).posteriorFrom bel F₀ γ 0 π = (X).priorFrom bel γ 0 π := by
  unfold Trial.posteriorFrom Trial.priorFrom
  simp only [startF_zero]

private theorem policies_univ : (Finset.univ : Finset (Policy (Fin ActionN) 1)) =
    {attemptPolicy, returnPolicy} := by
  ext π
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases hπ : actionEquiv.symm (π 0) <;> [left; right]
  · funext j
    fin_cases j
    have h := actionEquiv.apply_symm_apply (π 0)
    rw [hπ] at h
    simpa [attemptPolicy] using h.symm
  · funext j
    fin_cases j
    have h := actionEquiv.apply_symm_apply (π 0)
    rw [hπ] at h
    simpa [returnPolicy] using h.symm

private theorem policies_ne : attemptPolicy ≠ returnPolicy := by
  intro h
  have := congrFun h 0
  simp [attemptPolicy, returnPolicy] at this

/-- The two-way habit-weighted softmax, including zero-weight policies. -/
theorem posteriorFrom_zero_eq_two_G_weighted (γ : PolicyTemperature) (π : Policy (Fin ActionN) 1) :
    let w := fun p => ENNReal.ofReal (c.e.weight p) *
      EReal.exp (-((policyPrecision γ : EReal) * G₀ p 0))
    (X).posteriorFrom bel F₀ γ 0 π = w π / (w attemptPolicy + w returnPolicy) := by
  rw [posteriorFrom_zero_eq_priorFrom]
  unfold Trial.priorFrom extendedPolicyPosterior extendedPolicyWeight
  rw [policies_univ, Finset.sum_insert (by simpa using policies_ne), Finset.sum_singleton]
  simp only [sub_zero]
  rfl

/-- The two logits are `ln E − γG`, with zero habit weight assigned zero
mass (the exponential of a bottom logit). As in the general stock instance,
one positive weight suffices for a nonzero normalizing denominator. -/
theorem posteriorFrom_zero_eq_two_G_softmax (γ : PolicyTemperature)
    (hE : ∃ p, 0 < c.e.weight p) (π : Policy (Fin ActionN) 1) :
    let w := fun p => if 0 < c.e.weight p then
      ENNReal.ofReal (Real.exp (Real.log (c.e.weight p) - policyPrecision γ * score p)) else 0
    (X).posteriorFrom bel F₀ γ 0 π = w π / (w attemptPolicy + w returnPolicy) ∧
      w attemptPolicy + w returnPolicy ≠ 0 := by
  have hw (p : Policy (Fin ActionN) 1) : ENNReal.ofReal (c.e.weight p) *
      EReal.exp (-((policyPrecision γ : EReal) * G₀ p 0)) =
      if 0 < c.e.weight p then
        ENNReal.ofReal (Real.exp (Real.log (c.e.weight p) - policyPrecision γ * score p)) else 0 := by
    split_ifs with hp
    · rw [startG_zero_eq_choiceScore, ← EReal.coe_mul, ← EReal.coe_neg, EReal.exp_coe,
        sub_eq_add_neg, Real.exp_add, Real.exp_log hp, ENNReal.ofReal_mul hp.le]
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hp)]
  have hp (p : Policy (Fin ActionN) 1) : p = attemptPolicy ∨ p = returnPolicy := by
    have hm : p ∈ (Finset.univ : Finset (Policy (Fin ActionN) 1)) := Finset.mem_univ p
    simpa only [policies_univ, Finset.mem_insert, Finset.mem_singleton] using hm
  dsimp only
  constructor
  · rw [posteriorFrom_zero_eq_two_G_weighted]
    simp only [hw]
  · obtain ⟨p, hpos⟩ := hE
    rcases hp p with rfl | rfl
    · simp [hpos, Real.exp_pos]
    · simp [hpos, Real.exp_pos]

/-- The local return obligation compares the two policies' actual G values. -/
theorem local_attempt_obligation_iff (residual : ResidualId) :
    LocalReturnEFEObligation (attemptInsufficientRequest residual) (G₀ returnPolicy 0)
      (consideredAttemptEFE residual (G₀ attemptPolicy 0)) ↔
    G₀ returnPolicy 0 ≤ G₀ attemptPolicy 0 := by
  simp [LocalReturnEFEObligation, attemptInsufficientRequest, consideredAttemptEFE]

theorem local_attempt_obligation_refused_of_attempt_preferred (residual : ResidualId)
    (hbetter : G₀ attemptPolicy 0 < G₀ returnPolicy 0) :
    ¬ LocalReturnEFEObligation (attemptInsufficientRequest residual) (G₀ returnPolicy 0)
      (consideredAttemptEFE residual (G₀ attemptPolicy 0)) := by
  rw [local_attempt_obligation_iff]
  exact not_le_of_gt hbetter

end Choice

section Plant

local notation "sH" => stateEquiv (ClaimTruth.holds, Probe.notProbed)
local notation "sF" => stateEquiv (ClaimTruth.fails, Probe.notProbed)
local notation "dummy" => observationEquiv (none, CostBucket.low)

/-- Positive off-seed A counts: start with unit counts, then add one to
exactly the low-cost no-answer cell of the holds/not-probed column. The
other tables can be taken from any positive slice. -/
noncomputable def plantTables (base : SliceTables) : SliceTables :=
  { base with
    a := ⟨fun o s => 1 + if o = dummy ∧ s = sH then 1 else 0,
      by intro o s; split_ifs <;> norm_num⟩ }

private theorem plant_likelihoods (base : SliceTables) (β : PolicyTemperature) :
    let m := (generalTrial (plantTables base) β (1/2) (by norm_num) (by norm_num)).gen.model
    m.A sH dummy ≠ m.A sF dummy := by
  change (plantTables base).model.A sH dummy ≠ (plantTables base).model.A sF dummy
  rw [Concentrations.model_A, Concentrations.model_A]
  have hV : Fintype.card ObservationValue = 2 := by decide
  have hC : Fintype.card CostBucket = 4 := by decide
  have htruth : ClaimTruth.fails ≠ ClaimTruth.holds := by decide
  norm_num [plantTables, Finset.sum_add_distrib, hV, hC, htruth]

/-- The removed hard step-0 stream, used only by the regression theorem below. -/
private noncomputable def dummyHardStream : ℕ → Fin ObservationN := fun _ => dummy

/-- Feeding the old dummy through hard Bayes changes the handed half/half
belief; receiving nothing leaves it unchanged, on the very same tables. -/
theorem dummy_changes_prior (base : SliceTables) (β : PolicyTemperature)
    (cell : Fin ObservationN) (π : Policy (Fin ActionN) 1) :
    let t := generalTrial (plantTables base) β (1/2) (by norm_num) (by norm_num)
    let d := (handedPrior (1/2) (by norm_num) (by norm_num)).first
    t.beliefUnder dummyHardStream π 0 ≠ some d ∧
      startBelief (plantTables base) β (1/2) (by norm_num) (by norm_num) cell π 0 = some d := by
  dsimp only
  refine ⟨?_, startBelief_zero_eq_handed _ _ _ _ _ _ _⟩
  let m := (generalTrial (plantTables base) β (1/2) (by norm_num) (by norm_num)).gen.model
  let d := (handedPrior (1/2) (by norm_num) (by norm_num)).first
  intro h
  change bayesUpdate m noTransition noTransition_nonneg dummy d = some d at h
  have he := bayesUpdate_eq_some _ _ _ _ _ _ h
  rw [exactBeliefUpdate_def, exactUpdate, predictedState_noTransition] at he
  split_ifs at he with hz
  have hf := Option.some.inj he
  have hdH : d.p sH = 1/2 := by norm_num [d, handedPrior, LifecycleTurnModel.initial]
  have hdF : d.p sF = 1/2 := by norm_num [d, handedPrior, LifecycleTurnModel.initial]
  have hH := congrFun hf sH
  have hF := congrFun hf sF
  rw [hdH] at hH
  rw [hdF] at hF
  apply plant_likelihoods base β
  have hmul := (div_left_inj' hz).mp (hH.trans hF.symm)
  linarith

end Plant

end DarkTower.WarMachine.LifecycleCountSliceStart
