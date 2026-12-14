import DarkTower.AIF.StepRecord
import DarkTower.AIF.PrecisionExists
import DarkTower.AIF.Modalities
import DarkTower.AIF.ScaledLikelihood
import DarkTower.AIF.DeepTrial

/-!
# The quantities `Turn` defines give a valid step record

Diagram queue DQ11 (`futon2 wm-defproject.clj`); plan read by claude-11
(whistle r37, 2026-12-14). `StepRecord` says what a run must record of one
step and `StepRecord.Valid` what the recorded values must satisfy. Nothing
showed that a step of `Turn` satisfies it. This module builds the record of a
step from `Turn`'s own quantities and proves it valid, exactly (tolerance 0).

The trial is over `Fin nS` states, `Fin nO` outcomes and `Fin nU` actions,
with `H` actions; `pol` numbers its policies.

* `Trial.turnRecord`: the record of turn `t < H`, from the observations and
  the run's results `out`. `Trial.turnRecord_valid`: **it is valid**, given
  that the turn's result is a result of `Turn` (`Trial.Yields`), that the
  preferences are positive distributions at the steps of the trial, and that
  some policy with positive habit still has a belief.
* `Trial.lastRecord`, `Trial.lastRecord_valid`: the last step, where no
  action remains, at the starting temperature.

## Which fields are `Turn`'s own

* **`Turn`'s own definitions**: the model, preferences, habit, starting
  temperature and policies; the belief under each policy
  (`Trial.beliefUnder`) and `F` (`Trial.freeEnergy`); `G`
  (`Trial.expectedFreeEnergy`); the posterior and the prior over policies
  (`Trial.policyPosterior`, `Trial.policyPrior`); the temperature and the
  action of the turn's result; what is handed down
  (`Trial.predictedOutcomeAt` on the outcomes observed).
* **The prior before the observation** is `Turn`'s belief at the step before
  pushed through the policy's action (`recPrior`), and `F` before is `Turn`'s
  `F` at the step before. That `Turn`'s belief at the step is the Bayes
  update of that prior, and `Turn`'s `F` is `F` before less the logarithm of
  the evidence, are proved (`belief_of_prior`, `belief_spec`,
  `freeEnergy_toReal_step`), from `Trial.beliefUnder_succ` and
  `Trial.stepFreeEnergy_succ`.
* **The terms of `G`** (risk, ambiguity, novelty) are the record's own
  rollout from the belief. What is proved is that their combination is
  `Turn`'s `G` (`expectedFreeEnergy_eq_record`), through
  `predState_eq_rollout`: the record's rollout is the planning model's.
* **The logarithms** recorded are the logarithms of `Turn`'s evidence,
  posterior and prior; `log_toReal_posterior` gives the posterior's logarithm
  as `ln E − F − G/β` less the logarithm of the normaliser, which is why the
  log-odds are the differences of the scores.
* **The action clause** is proved from `Turn`'s own rule (`Trial.Selects`):
  the record's action mass is `Turn`'s as a real number
  (`actionMass_toStepRecord`).
* **What is handed down** is tied to `Turn`: `predictedOutcomeAt_eq_record`.
* **The state estimate** recorded at a step is the posterior-weighted belief.
  `Turn` has no separate definition of the filtered estimate at a step, so
  this field is that formula and its clause holds by definition. The
  end-of-run estimates that learning uses are in `TrialRecord`, and nothing
  here is about them.

## Declared

* Preferences must be positive at the steps of the trial, as
  `StepRecord.PreferenceValid` asks; a trial read from counts has that
  (`Concentrations.preference_pos`).
* This is one step. That a run of a trial gives a valid `TrialRecord` (the
  chain between steps, the stop, learning) is not proved here; the chain's
  content is `recPrior` and `recFBefore`, which already read the step
  before.
* Observations are outcomes. A step that receives a soft vector or nothing
  (`RunRecord.ValidRcv`) is not covered.
-/

namespace DarkTower.AIF

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

namespace Trial

variable {nP nS nO nU H : ℕ} (x : Trial (Fin nS) (Fin nO) (Fin nU) H)
  (pol : Fin nP ≃ Policy (Fin nU) H) (o : ℕ → Fin nO) (t : Fin (H + 1))
  (β : PolicyTemperature) (act : Option (Fin nU))

/-- Each policy's belief before the observation at step `t`. -/
noncomputable def recPrior (p : Fin nP) : Option (Fin nS → ℝ) :=
  match t.val with
  | 0 => some x.gen.model.q₀
  | k + 1 => (x.beliefUnder o (pol p) k).map fun b =>
      predictedState (x.gen.model.B (x.actionAt (pol p) k)) b.p

/-- `F` of each policy before step `t`. -/
noncomputable def recFBefore (p : Fin nP) : Option ℝ :=
  match t.val with
  | 0 => some 0
  | k + 1 => (x.beliefUnder o (pol p) k).map fun _ => (x.freeEnergy o (pol p) k).toReal

/-- The record of step `t` with the terms of `G` left at 0; `toStepRecord`
fills them in from this record's own rollout. -/
noncomputable def baseRecord : StepRecord nP nS nO nU H where
  step := t
  A := x.gen.model.A
  B := x.gen.model.B
  D := x.gen.model.q₀
  W := x.novelty
  C := fun τ => x.gen.C.mass τ.val
  E := fun p => ⟨x.gen.E.weight (pol p), .computed⟩
  beta0 := x.betaPrior.beta
  policy := fun p => pol p
  obs := o t.val
  priorUnder := x.recPrior pol o t
  FBefore := x.recFBefore pol o t
  logEvidence := fun p =>
    (x.beliefUnder o (pol p) t.val).bind fun _ =>
      (x.recPrior pol o t p).map fun pr => Real.log (∑ s, x.gen.model.A s (o t.val) * pr s)
  belief := fun p => (x.beliefUnder o (pol p) t.val).map (·.p)
  F := fun p => ⟨(x.beliefUnder o (pol p) t.val).map fun _ =>
    (x.freeEnergy o (pol p) t.val).toReal, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun p => (x.expectedFreeEnergy o (pol p) t.val).toReal
  logPosterior := fun p =>
    (x.beliefUnder o (pol p) t.val).bind fun _ =>
      if 0 < x.gen.E.weight (pol p) then
        some (Real.log (x.policyPosterior o β t.val (pol p)).toReal)
      else none
  posterior := fun p => (x.policyPosterior o β t.val (pol p)).toReal
  logPrior := fun p =>
    (x.beliefUnder o (pol p) t.val).bind fun _ =>
      if 0 < x.gen.E.weight (pol p) then
        some (Real.log (x.policyPrior o β t.val (pol p)).toReal)
      else none
  policyPrior := fun p => (x.policyPrior o β t.val (pol p)).toReal
  beta := β.beta
  stateEstimate := fun s => ∑ p, (x.policyPosterior o β t.val (pol p)).toReal *
    (match x.beliefUnder o (pol p) t.val with
     | some b => b.p s
     | none => 0)
  action := act
  handedDown := none
  handedFirst := if t.val = 0 then some fun o' => ∑ s, x.gen.model.A s o' * x.gen.model.q₀ s
    else none

/-- **The record of step `t` of a trial**, from the quantities `Turn` defines:
the temperature `β` and the action `act` are those of the turn's result, and
`handed` is what was handed down. -/
noncomputable def toStepRecord (handed : Option (Fin nO → ℝ)) : StepRecord nP nS nO nU H :=
  let r := x.baseRecord pol o t β act
  { r with
    risk := fun p => ⟨match r.belief p with
      | some b => r.riskOf p b
      | none => 0, .computed⟩
    ambiguity := fun p => ⟨match r.belief p with
      | some b => r.ambiguityOf p b
      | none => 0, .computed⟩
    novelty := fun p => ⟨match r.belief p with
      | some b => r.noveltyOf p b
      | none => 0, .computed⟩
    handedDown := handed }

/-! ### The rollout of the record is the rollout of the planning model -/

/-- The state the record predicts `k` steps on is the planning model's
rollout along the rest of the policy, for the steps the trial still has. -/
theorem predState_eq_rollout (p : Fin nP) (b : Belief (Fin nS)) (ht : t.val < H) :
    ∀ k, k ≤ H - t.val → ∀ s,
      (x.baseRecord pol o t β act).predState p b.p k s =
        rolloutState (planningModel x.gen.model b)
          (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy (pol p) t.val)) k s := by
  intro k
  induction k with
  | zero => intro _ s; rfl
  | succ k ih =>
    intro hk s
    have hlt : t.val + k < H := by omega
    have hk' : k < H - t.val := by omega
    unfold StepRecord.predState
    rw [rolloutState_succ]
    have hstep : (x.baseRecord pol o t β act).step.val + k < H := hlt
    rw [dif_pos hstep]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    rw [ih (by omega) s₀, policySeq_lt _ _ k hk', mul_comm]
    rfl

/-- The outcome the record predicts is the planning model's. -/
theorem predOutcome_eq (p : Fin nP) (b : Belief (Fin nS)) (ht : t.val < H) (k : ℕ)
    (hk : k ≤ H - t.val) (o' : Fin nO) :
    (x.baseRecord pol o t β act).predOutcome p b.p k o' =
      predictedOutcome (planningModel x.gen.model b)
        (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy (pol p) t.val)) k o' := by
  unfold StepRecord.predOutcome predictedOutcome
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [x.predState_eq_rollout pol o t β act p b ht k hk s, mul_comm]
  rfl

theorem riskOf_eq (p : Fin nP) (b : Belief (Fin nS)) (ht : t.val < H) :
    (x.baseRecord pol o t β act).riskOf p b.p =
      ∑ τ : Fin (H - t.val), ∑ o',
        predictedOutcome (planningModel x.gen.model b)
            (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy (pol p) t.val)) (τ.val + 1) o' *
          Real.log (predictedOutcome (planningModel x.gen.model b)
            (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy (pol p) t.val)) (τ.val + 1) o' /
            (x.gen.C.shift t.val).mass (τ.val + 1) o') := by
  unfold StepRecord.riskOf
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun o' _ => ?_
  rw [x.predOutcome_eq pol o t β act p b ht (k.val + 1) (by have hk : k.val < H - t.val := k.isLt; omega) o']
  rfl

theorem ambiguityOf_eq (p : Fin nP) (b : Belief (Fin nS)) (ht : t.val < H) :
    (x.baseRecord pol o t β act).ambiguityOf p b.p =
      ∑ τ : Fin (H - t.val),
        stepAmbiguity (planningModel x.gen.model b)
          (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy (pol p) t.val)) (τ.val + 1) := by
  unfold StepRecord.ambiguityOf stepAmbiguity rowEntropy
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [x.predState_eq_rollout pol o t β act p b ht (k.val + 1) (by have hk : k.val < H - t.val := k.isLt; omega) s]
  rfl

theorem noveltyOf_eq (p : Fin nP) (b : Belief (Fin nS)) (ht : t.val < H) :
    (x.baseRecord pol o t β act).noveltyOf p b.p = x.noveltyFrom b (pol p) t.val ht := by
  unfold StepRecord.noveltyOf Trial.noveltyFrom Trial.noveltyStep
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [x.predState_eq_rollout pol o t β act p b ht (k.val + 1) (by have hk : k.val < H - t.val := k.isLt; omega) s]
  rfl

/-- **`Turn`'s `G` as a real number**, against preferences that are positive
at the steps of the trial: risk plus ambiguity less novelty, in the record's
form. -/
theorem expectedFreeEnergy_eq_record (hC : ∀ τ, τ ≤ H → ∀ o', 0 < x.gen.C.mass τ o')
    (p : Fin nP) (b : Belief (Fin nS)) (hb : x.beliefUnder o (pol p) t.val = some b) :
    x.expectedFreeEnergy o (pol p) t.val =
      ↑((x.baseRecord pol o t β act).riskOf p b.p +
          (x.baseRecord pol o t β act).ambiguityOf p b.p -
          (x.baseRecord pol o t β act).noveltyOf p b.p) := by
  unfold Trial.expectedFreeEnergy
  rw [hb]
  by_cases ht : t.val < H
  · simp only [dif_pos ht]
    rw [x.riskOf_eq pol o t β act p b ht, x.ambiguityOf_eq pol o t β act p b ht,
      x.noveltyOf_eq pol o t β act p b ht, EReal.coe_sub]
    congr 1
    rw [expectedFreeEnergy_def]
    unfold horizonEFE
    rw [← Finset.sum_add_distrib, Modal.coe_sum_ereal]
    refine Finset.sum_congr rfl fun τ _ => ?_
    have hpos : ∀ o', 0 < (x.gen.C.shift t.val).mass (τ.val + 1) o' := fun o' =>
      hC (t.val + (τ.val + 1)) (by have := τ.isLt; omega) o'
    show risk _ _ _ ((x.gen.C.shift t.val).mass (τ.val + 1)) + ↑(stepAmbiguity _ _ _) = _
    rw [Modal.risk_of_pos _ _ _ _ hpos, ← EReal.coe_add]
  · simp only [dif_neg ht]
    haveI : IsEmpty (Fin (H - (x.baseRecord pol o t β act).step.val)) := by
      have : H - t.val = 0 := by have := t.isLt; omega
      show IsEmpty (Fin (H - t.val))
      rw [this]; infer_instance
    simp [StepRecord.riskOf, StepRecord.ambiguityOf, StepRecord.noveltyOf]

/-! ### The model and the preferences -/

theorem toStepRecord_model (handed : Option (Fin nO → ℝ)) :
    (x.toStepRecord pol o t β act handed).ModelValid 0 := by
  refine ⟨fun s => ⟨x.gen.model.A_nonneg s, ?_⟩, fun u s => ⟨x.gen.model.B_nonneg u s, ?_⟩,
    ⟨x.gen.model.q₀_nonneg, ?_⟩, fun o' s => x.novelty_nonneg o' s⟩
  · show |∑ i, x.gen.model.A s i - 1| ≤ 0
    rw [x.gen.model.A_colsum s]; simp
  · show |∑ i, x.gen.model.B u s i - 1| ≤ 0
    rw [x.gen.model.B_rowsum u s]; simp
  · show |∑ i, x.gen.model.q₀ i - 1| ≤ 0
    rw [x.gen.model.q₀_sum]; simp

theorem toStepRecord_preference (handed : Option (Fin nO → ℝ))
    (hC : ∀ τ, τ ≤ H → (∀ o', 0 < x.gen.C.mass τ o') ∧ ∑ o', x.gen.C.mass τ o' = 1) :
    (x.toStepRecord pol o t β act handed).PreferenceValid 0 := by
  intro τ
  have h := hC τ.val (Nat.le_of_lt_succ τ.isLt)
  refine ⟨⟨fun o' => (h.1 o').le, ?_⟩, h.1⟩
  show |∑ i, x.gen.C.mass τ.val i - 1| ≤ 0
  rw [h.2]; simp

/-! ### Belief and F -/

/-- The evidence a prior gives the observation at step `t`. -/
noncomputable def recEvidence (pr : Fin nS → ℝ) : ℝ := ∑ s, x.gen.model.A s (o t.val) * pr s

theorem map_p_bayesUpdate (M : ForwardModel (Fin nS) (Fin nO) (Fin nU))
    (B : Fin nS → Fin nS → ℝ) (hB : ∀ s s', 0 ≤ B s s') (o' : Fin nO) (b : Belief (Fin nS)) :
    (bayesUpdate M B hB o' b).map (·.p) =
      if ∑ z, M.A z o' * predictedState B b.p z = 0 then none
      else some fun z => M.A z o' * predictedState B b.p z /
        ∑ z', M.A z' o' * predictedState B b.p z' := by
  rw [bayesUpdate_p]
  rfl

/-- **The belief at step `t` is the Bayes update of the recorded prior**:
`Turn`'s belief under a policy, in the record's terms. -/
theorem belief_of_prior (p : Fin nP) :
    (x.beliefUnder o (pol p) t.val).map (·.p) =
      match x.recPrior pol o t p with
      | some pr =>
        if x.recEvidence o t pr = 0 then none
        else some fun z => x.gen.model.A z (o t.val) * pr z / x.recEvidence o t pr
      | none => none := by
  obtain ⟨tv, htv⟩ := t
  cases tv with
  | zero =>
    show (bayesUpdate x.gen.model noTransition noTransition_nonneg (o 0)
      (initialBeliefAsBelief x.gen.model)).map (·.p) = _
    rw [map_p_bayesUpdate]
    simp only [recPrior, recEvidence]
    have : predictedState noTransition (initialBeliefAsBelief x.gen.model).p = x.gen.model.q₀ :=
      predictedState_noTransition _
    rw [this]
  | succ k =>
    simp only [recPrior, recEvidence]
    cases hb : x.beliefUnder o (pol p) k with
    | none =>
      rw [x.beliefUnder_none_succ o (pol p) k hb]
      rfl
    | some b =>
      rw [x.beliefUnder_succ o (pol p) k hb, map_p_bayesUpdate]
      rfl

theorem recPrior_zero (h : t.val = 0) (p : Fin nP) :
    x.recPrior pol o t p = some x.gen.model.q₀ := by
  obtain ⟨tv, htv⟩ := t
  obtain rfl : tv = 0 := h
  rfl

theorem recFBefore_zero (h : t.val = 0) (p : Fin nP) : x.recFBefore pol o t p = some 0 := by
  obtain ⟨tv, htv⟩ := t
  obtain rfl : tv = 0 := h
  rfl

theorem recPrior_isSome_iff (p : Fin nP) :
    (x.recPrior pol o t p).isSome ↔ (x.recFBefore pol o t p).isSome := by
  obtain ⟨tv, htv⟩ := t
  cases tv with
  | zero => simp [recPrior, recFBefore]
  | succ k => simp [recPrior, recFBefore]

/-- A recorded prior is a distribution. -/
theorem recPrior_dist (p : Fin nP) {pr : Fin nS → ℝ} (h : x.recPrior pol o t p = some pr) :
    (∀ s, 0 ≤ pr s) ∧ ∑ s, pr s = 1 := by
  obtain ⟨tv, htv⟩ := t
  cases tv with
  | zero =>
    simp only [recPrior, Option.some.injEq] at h
    subst h
    exact ⟨x.gen.model.q₀_nonneg, x.gen.model.q₀_sum⟩
  | succ k =>
    simp only [recPrior, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    exact ⟨fun s => predictedState_nonneg _ _ (x.gen.model.B_nonneg _) b.nonneg s,
      predictedState_sum _ _ (x.gen.model.B_rowsum _) b.sum_one⟩

theorem recEvidence_nonneg (p : Fin nP) {pr : Fin nS → ℝ}
    (h : x.recPrior pol o t p = some pr) : 0 ≤ x.recEvidence o t pr :=
  Finset.sum_nonneg fun s _ =>
    mul_nonneg (x.gen.model.A_nonneg s _) ((x.recPrior_dist pol o t p h).1 s)

/-- Where a policy has a belief at step `t`, it had a prior, the prior gave
the observation positive probability, and the belief is the Bayes update. -/
theorem belief_spec (p : Fin nP) {b : Belief (Fin nS)}
    (hb : x.beliefUnder o (pol p) t.val = some b) :
    ∃ pr, x.recPrior pol o t p = some pr ∧ 0 < x.recEvidence o t pr ∧
      b.p = fun z => x.gen.model.A z (o t.val) * pr z / x.recEvidence o t pr := by
  have h := x.belief_of_prior pol o t p
  rw [hb] at h
  cases hpr : x.recPrior pol o t p with
  | none => rw [hpr] at h; exact absurd h (by simp)
  | some pr =>
    rw [hpr] at h
    by_cases hz : x.recEvidence o t pr = 0
    · simp [hz] at h
    · simp only [hz, if_false, Option.map_some, Option.some.injEq] at h
      exact ⟨pr, rfl, lt_of_le_of_ne (x.recEvidence_nonneg pol o t p hpr) (Ne.symm hz), h⟩

/-- Where a policy has a prior that gives the observation positive
probability, it has a belief. -/
theorem belief_isSome_of_prior (p : Fin nP) {pr : Fin nS → ℝ}
    (hpr : x.recPrior pol o t p = some pr) (hpos : 0 < x.recEvidence o t pr) :
    (x.beliefUnder o (pol p) t.val).isSome := by
  have h := x.belief_of_prior pol o t p
  rw [hpr] at h
  simp only [if_neg hpos.ne'] at h
  cases hb : x.beliefUnder o (pol p) t.val with
  | none => rw [hb] at h; exact absurd h (by simp)
  | some b => rfl

/-- **`F` at step `t` is `F` before less the logarithm of the evidence.** -/
theorem freeEnergy_toReal_step (p : Fin nP) {b : Belief (Fin nS)}
    (hb : x.beliefUnder o (pol p) t.val = some b) {pr : Fin nS → ℝ} {fb : ℝ}
    (hpr : x.recPrior pol o t p = some pr) (hfb : x.recFBefore pol o t p = some fb) :
    (x.freeEnergy o (pol p) t.val).toReal = fb - Real.log (x.recEvidence o t pr) := by
  obtain ⟨tv, htv⟩ := t
  cases tv with
  | zero =>
    simp only [recPrior, Option.some.injEq] at hpr
    simp only [recFBefore, Option.some.injEq] at hfb
    subst hpr; subst hfb
    show (x.stepFreeEnergy o (pol p) 0).toReal = _
    rw [x.stepFreeEnergy_zero o (pol p) hb, EReal.toReal_coe]
    simp only [observationProbability, predictedState_noTransition, recEvidence, zero_sub]
  | succ k =>
    obtain ⟨b0, hb0⟩ := x.beliefUnder_some_of_succ o (pol p) k hb
    simp only [recPrior, hb0, Option.map_some, Option.some.injEq] at hpr
    simp only [recFBefore, hb0, Option.map_some, Option.some.injEq] at hfb
    subst hpr; subst hfb
    show (x.freeEnergy o (pol p) k + x.stepFreeEnergy o (pol p) (k + 1)).toReal = _
    rw [x.stepFreeEnergy_succ o (pol p) k hb0 hb,
      EReal.toReal_add (x.freeEnergy_ne_top_of_beliefUnder_some o (pol p) k hb0)
        (x.freeEnergy_ne_bot o (pol p) k) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe]
    simp only [observationProbability, recEvidence]
    ring

theorem toStepRecord_belief (handed : Option (Fin nO → ℝ)) :
    (x.toStepRecord pol o t β act handed).BeliefValid 0 where
  first := fun h0 p => ⟨x.recPrior_zero pol o t h0 p, x.recFBefore_zero pol o t h0 p⟩
  prior_iff := fun p => x.recPrior_isSome_iff pol o t p
  prior_dist := fun p pr h => by
    obtain ⟨h1, h2⟩ := x.recPrior_dist pol o t p h
    exact ⟨h1, by rw [h2]; simp⟩
  belief_iff := fun p => by
    show ((x.beliefUnder o (pol p) t.val).map (·.p)).isSome ↔
      ∃ pr, x.recPrior pol o t p = some pr ∧ 0 < x.recEvidence o t pr
    constructor
    · intro h
      rw [Option.isSome_map] at h
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨pr, h1, h2, -⟩ := x.belief_spec pol o t p hb
      exact ⟨pr, h1, h2⟩
    · rintro ⟨pr, h1, h2⟩
      rw [Option.isSome_map]
      exact x.belief_isSome_of_prior pol o t p h1 h2
  belief_dist := fun p b h => by
    have h' : (x.beliefUnder o (pol p) t.val).map (·.p) = some b := h
    obtain ⟨b', -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact ⟨b'.nonneg, by rw [b'.sum_one]; simp⟩
  bayes := fun p pr b hpr hb s => by
    have h' : (x.beliefUnder o (pol p) t.val).map (·.p) = some b := hb
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨pr', h1, -, h3⟩ := x.belief_spec pol o t p hb'
    have hpr' : x.recPrior pol o t p = some pr := hpr
    obtain rfl : pr' = pr := Option.some.inj (h1.symm.trans hpr')
    show |b'.p s - x.gen.model.A s (o t.val) * pr' s / x.recEvidence o t pr'| ≤ 0
    rw [h3]; simp
  zero_iff := fun p pr b hpr hb s => by
    have h' : (x.beliefUnder o (pol p) t.val).map (·.p) = some b := hb
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨pr', h1, h2, h3⟩ := x.belief_spec pol o t p hb'
    have hpr' : x.recPrior pol o t p = some pr := hpr
    obtain rfl : pr' = pr := Option.some.inj (h1.symm.trans hpr')
    show b'.p s = 0 ↔ x.gen.model.A s (o t.val) * pr' s = 0
    rw [h3]
    simp [div_eq_zero_iff, h2.ne']
  F_iff := fun p => by
    show ((x.beliefUnder o (pol p) t.val).map _).isSome ↔
      ((x.beliefUnder o (pol p) t.val).map (·.p)).isSome
    simp [Option.isSome_map]
  logEvidence_iff := fun p => by
    show ((x.beliefUnder o (pol p) t.val).bind fun _ =>
        (x.recPrior pol o t p).map fun pr =>
          Real.log (∑ s, x.gen.model.A s (o t.val) * pr s)).isSome ↔
      ((x.beliefUnder o (pol p) t.val).map (·.p)).isSome
    cases hb : x.beliefUnder o (pol p) t.val with
    | none => simp
    | some b =>
      obtain ⟨pr, h1, -, -⟩ := x.belief_spec pol o t p hb
      simp [h1]
  logEvidence_eq := fun p pr l hpr hl => by
    have hpr' : x.recPrior pol o t p = some pr := hpr
    have hl' : ((x.beliefUnder o (pol p) t.val).bind fun _ =>
        (x.recPrior pol o t p).map fun pr =>
          Real.log (∑ s, x.gen.model.A s (o t.val) * pr s)) = some l := hl
    obtain ⟨b, hb, hl''⟩ := Option.bind_eq_some_iff.mp hl'
    obtain ⟨pr', h1, h2, -⟩ := x.belief_spec pol o t p hb
    obtain rfl : pr' = pr := Option.some.inj (h1.symm.trans hpr')
    rw [hpr'] at hl''
    simp only [Option.map_some, Option.some.injEq] at hl''
    subst hl''
    show Real.exp (Real.log (x.recEvidence o t pr') - 0) ≤ x.recEvidence o t pr' ∧
      x.recEvidence o t pr' ≤ Real.exp (Real.log (x.recEvidence o t pr') + 0)
    rw [sub_zero, add_zero, Real.exp_log h2]
    exact ⟨le_rfl, le_rfl⟩
  F_eq := fun p f fb l hf hfb hl => by
    have hf' : (x.beliefUnder o (pol p) t.val).map (fun _ =>
        (x.freeEnergy o (pol p) t.val).toReal) = some f := hf
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hf'
    obtain ⟨pr, h1, -, -⟩ := x.belief_spec pol o t p hb
    have hl' : ((x.beliefUnder o (pol p) t.val).bind fun _ =>
        (x.recPrior pol o t p).map fun pr =>
          Real.log (∑ s, x.gen.model.A s (o t.val) * pr s)) = some l := hl
    rw [hb, h1] at hl'
    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hl'
    subst hl'
    have hfb' : x.recFBefore pol o t p = some fb := hfb
    rw [x.freeEnergy_toReal_step pol o t p hb h1 hfb']
    show |fb - Real.log (x.recEvidence o t pr) - (fb - Real.log (x.recEvidence o t pr))| ≤ 0
    simp

/-! ### Expected free energy -/

/-- Filling in the terms of `G` does not change the rollout. -/
theorem toStepRecord_predState (handed : Option (Fin nO → ℝ)) (p : Fin nP)
    (b : Fin nS → ℝ) : ∀ k s,
      (x.toStepRecord pol o t β act handed).predState p b k s =
        (x.baseRecord pol o t β act).predState p b k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    unfold StepRecord.predState
    by_cases h : t.val + k < H
    · rw [dif_pos (show (x.toStepRecord pol o t β act handed).step.val + k < H from h),
        dif_pos (show (x.baseRecord pol o t β act).step.val + k < H from h)]
      exact Finset.sum_congr rfl fun s₀ _ => by rw [ih s₀]; rfl
    · rw [dif_neg (show ¬ (x.toStepRecord pol o t β act handed).step.val + k < H from h),
        dif_neg (show ¬ (x.baseRecord pol o t β act).step.val + k < H from h)]
      exact ih s

theorem toStepRecord_riskOf (handed : Option (Fin nO → ℝ)) (p : Fin nP) (b : Fin nS → ℝ) :
    (x.toStepRecord pol o t β act handed).riskOf p b =
      (x.baseRecord pol o t β act).riskOf p b := by
  unfold StepRecord.riskOf StepRecord.predOutcome
  simp only [toStepRecord_predState]
  rfl

theorem toStepRecord_ambiguityOf (handed : Option (Fin nO → ℝ)) (p : Fin nP)
    (b : Fin nS → ℝ) :
    (x.toStepRecord pol o t β act handed).ambiguityOf p b =
      (x.baseRecord pol o t β act).ambiguityOf p b := by
  unfold StepRecord.ambiguityOf
  simp only [toStepRecord_predState]
  rfl

theorem toStepRecord_noveltyOf (handed : Option (Fin nO → ℝ)) (p : Fin nP)
    (b : Fin nS → ℝ) :
    (x.toStepRecord pol o t β act handed).noveltyOf p b =
      (x.baseRecord pol o t β act).noveltyOf p b := by
  unfold StepRecord.noveltyOf
  simp only [toStepRecord_predState]
  rfl

theorem toStepRecord_g (handed : Option (Fin nO → ℝ))
    (hC : ∀ τ, τ ≤ H → ∀ o', 0 < x.gen.C.mass τ o') :
    (x.toStepRecord pol o t β act handed).GValid 0 where
  risk_eq := fun p b hb => by
    have hb' : (x.baseRecord pol o t β act).belief p = some b := hb
    rw [x.toStepRecord_riskOf pol o t β act handed p b]
    show |(match (x.baseRecord pol o t β act).belief p with
      | some b => (x.baseRecord pol o t β act).riskOf p b
      | none => 0) - (x.baseRecord pol o t β act).riskOf p b| ≤ 0 * β.beta
    rw [hb']; simp
  ambiguity_eq := fun p b hb => by
    have hb' : (x.baseRecord pol o t β act).belief p = some b := hb
    rw [x.toStepRecord_ambiguityOf pol o t β act handed p b]
    show |(match (x.baseRecord pol o t β act).belief p with
      | some b => (x.baseRecord pol o t β act).ambiguityOf p b
      | none => 0) - (x.baseRecord pol o t β act).ambiguityOf p b| ≤ 0 * β.beta
    rw [hb']; simp
  novelty_eq := fun p b hb => by
    have hb' : (x.baseRecord pol o t β act).belief p = some b := hb
    rw [x.toStepRecord_noveltyOf pol o t β act handed p b]
    show |(match (x.baseRecord pol o t β act).belief p with
      | some b => (x.baseRecord pol o t β act).noveltyOf p b
      | none => 0) - (x.baseRecord pol o t β act).noveltyOf p b| ≤ 0 * β.beta
    rw [hb']; simp
  sum_eq := fun p hb => by
    have hb' : ((x.beliefUnder o (pol p) t.val).map (·.p)).isSome := hb
    rw [Option.isSome_map] at hb'
    obtain ⟨b, hb''⟩ := Option.isSome_iff_exists.mp hb'
    have hbase : (x.baseRecord pol o t β act).belief p = some b.p := by
      show (x.beliefUnder o (pol p) t.val).map (·.p) = some b.p
      rw [hb'']; rfl
    show |(x.expectedFreeEnergy o (pol p) t.val).toReal -
      ((match (x.baseRecord pol o t β act).belief p with
          | some b => (x.baseRecord pol o t β act).riskOf p b
          | none => 0) +
        (match (x.baseRecord pol o t β act).belief p with
          | some b => (x.baseRecord pol o t β act).ambiguityOf p b
          | none => 0) -
        (match (x.baseRecord pol o t β act).belief p with
          | some b => (x.baseRecord pol o t β act).noveltyOf p b
          | none => 0))| ≤ 0 * β.beta
    rw [hbase, x.expectedFreeEnergy_eq_record pol o t β act hC p b hb'', EReal.toReal_coe]
    simp
  novelty_zero := fun _ _ h => by cases h
  ambiguity_zero := fun _ _ h => by cases h

end Trial

/-! ### The posterior as a real number, and its logarithm -/

namespace PrecisionExists

variable {P : Type*} [Fintype P] (t : PolicyTemperature) (E : Habit P) (F G : P → EReal)

/-- A policy with nonzero weight has positive posterior. -/
theorem toReal_posterior_pos (hF : ∀ π, F π ≠ ⊥) (hG : ∀ π, G π ≠ ⊥) (π : P)
    (hw : weightOf (E.weight π) (F π) (G π) ≠ 0) :
    0 < (extendedPolicyPosterior t E F G π).toReal := by
  rw [toReal_posterior t E F G hF hG]
  have hnn := fun j => weightOf_nonneg (E.weight j) (E.nonneg j) (F j) (G j)
  exact div_pos (mul_pos (lt_of_le_of_ne (hnn π) (Ne.symm hw)) (Real.exp_pos _))
    (Z_pos _ _ _ hnn ⟨π, hw⟩)

/-- **The logarithm of the posterior**: `ln E − F − G/β`, less the logarithm
of the normaliser. -/
theorem log_toReal_posterior (hF : ∀ π, F π ≠ ⊥) (hG : ∀ π, G π ≠ ⊥) (π : P)
    (hw : weightOf (E.weight π) (F π) (G π) ≠ 0) :
    Real.log (extendedPolicyPosterior t E F G π).toReal =
      Real.log (E.weight π) - (F π).toReal - (G π).toReal / t.beta -
        Real.log (Z (fun j => weightOf (E.weight j) (F j) (G j)) (fun j => (G j).toReal)
          (policyPrecision t)) := by
  rw [toReal_posterior t E F G hF hG]
  obtain ⟨he, hf, hg⟩ := (weightOf_ne_zero_iff _ _ _).mp hw
  have hwv : weightOf (E.weight π) (F π) (G π) = E.weight π * Real.exp (-(F π).toReal) := by
    unfold weightOf
    rw [if_neg (by tauto)]
  have hnn := fun j => weightOf_nonneg (E.weight j) (E.nonneg j) (F j) (G j)
  have hZ := Z_pos (fun j => weightOf (E.weight j) (F j) (G j)) (fun j => (G j).toReal)
    (policyPrecision t) hnn ⟨π, hw⟩
  rw [hwv, Real.log_div (mul_ne_zero (mul_ne_zero he (Real.exp_pos _).ne')
      (Real.exp_pos _).ne') hZ.ne',
    Real.log_mul (mul_ne_zero he (Real.exp_pos _).ne') (Real.exp_pos _).ne',
    Real.log_mul he (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  unfold policyPrecision
  ring

/-- A posterior mass is at most one. -/
theorem extendedPolicyPosterior_le_one (π : P) : extendedPolicyPosterior t E F G π ≤ 1 := by
  unfold extendedPolicyPosterior
  apply ENNReal.div_le_of_le_mul
  rw [one_mul]
  exact Finset.single_le_sum (f := fun π' => extendedPolicyWeight t E F G π')
    (fun _ _ => zero_le) (Finset.mem_univ π)

theorem extendedPolicyPosterior_ne_top (π : P) : extendedPolicyPosterior t E F G π ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (extendedPolicyPosterior_le_one t E F G π)

end PrecisionExists

namespace Trial

variable {nP nS nO nU H : ℕ} (x : Trial (Fin nS) (Fin nO) (Fin nU) H)
  (pol : Fin nP ≃ Policy (Fin nU) H) (o : ℕ → Fin nO) (t : Fin (H + 1))
  (β : PolicyTemperature) (act : Option (Fin nU))

/-! ### Posterior and temperature -/

theorem expectedFreeEnergy_top_of_none (π : Policy (Fin nU) H)
    (hb : x.beliefUnder o π t.val = none) : x.expectedFreeEnergy o π t.val = ⊤ := by
  unfold Trial.expectedFreeEnergy
  rw [hb]

section Positive

variable (hC : ∀ τ, τ ≤ H → ∀ o', 0 < x.gen.C.mass τ o')
include hC pol

theorem expectedFreeEnergy_coe_of_some (π : Policy (Fin nU) H) {b : Belief (Fin nS)}
    (hb : x.beliefUnder o π t.val = some b) :
    ∃ g : ℝ, x.expectedFreeEnergy o π t.val = (g : EReal) := by
  have hb' : x.beliefUnder o (pol (pol.symm π)) t.val = some b := by
    rw [Equiv.apply_symm_apply]; exact hb
  have h := x.expectedFreeEnergy_eq_record pol o t ⟨1, one_pos⟩ none hC (pol.symm π) b hb'
  rw [Equiv.apply_symm_apply] at h
  exact ⟨_, h⟩

theorem expectedFreeEnergy_ne_bot (π : Policy (Fin nU) H) :
    x.expectedFreeEnergy o π t.val ≠ ⊥ := by
  cases hb : x.beliefUnder o π t.val with
  | none => rw [x.expectedFreeEnergy_top_of_none o t π hb]; simp
  | some b =>
    obtain ⟨g, hg⟩ := x.expectedFreeEnergy_coe_of_some pol o t hC π hb
    rw [hg]; exact EReal.coe_ne_bot _

theorem expectedFreeEnergy_ne_top_iff (π : Policy (Fin nU) H) :
    x.expectedFreeEnergy o π t.val ≠ ⊤ ↔ (x.beliefUnder o π t.val).isSome := by
  cases hb : x.beliefUnder o π t.val with
  | none => simp [x.expectedFreeEnergy_top_of_none o t π hb]
  | some b =>
    obtain ⟨g, hg⟩ := x.expectedFreeEnergy_coe_of_some pol o t hC π hb
    simp [hg]

/-- A policy has nonzero weight in the posterior exactly when its habit is
positive and it has a belief. -/
theorem weight_ne_zero_iff (π : Policy (Fin nU) H) :
    PrecisionExists.weightOf (x.gen.E.weight π) (x.freeEnergy o π t.val)
        (x.expectedFreeEnergy o π t.val) ≠ 0 ↔
      0 < x.gen.E.weight π ∧ (x.beliefUnder o π t.val).isSome := by
  rw [PrecisionExists.weightOf_ne_zero_iff, x.expectedFreeEnergy_ne_top_iff pol o t hC π]
  constructor
  · rintro ⟨he, hf, hg⟩
    exact ⟨lt_of_le_of_ne (x.gen.E.nonneg π) (Ne.symm he), hg⟩
  · rintro ⟨he, hb⟩
    refine ⟨he.ne', ?_, hb⟩
    rw [Ne, x.freeEnergy_eq_top_iff]
    exact Option.ne_none_iff_isSome.mpr hb

/-- The same for the prior over policies. -/
theorem priorWeight_ne_zero_iff (π : Policy (Fin nU) H) :
    PrecisionExists.weightOf (x.gen.E.weight π) 0 (x.expectedFreeEnergy o π t.val) ≠ 0 ↔
      0 < x.gen.E.weight π ∧ (x.beliefUnder o π t.val).isSome := by
  rw [PrecisionExists.weightOf_ne_zero_iff, x.expectedFreeEnergy_ne_top_iff pol o t hC π]
  constructor
  · rintro ⟨he, -, hg⟩
    exact ⟨lt_of_le_of_ne (x.gen.E.nonneg π) (Ne.symm he), hg⟩
  · rintro ⟨he, hb⟩
    exact ⟨he.ne', by simp, hb⟩

end Positive

theorem bind_ite_eq_some {α γ : Type*} (ob : Option α) (c : Prop) [Decidable c] (v l : γ)
    (h : (ob.bind fun _ => if c then some v else none) = some l) :
    ob.isSome ∧ c ∧ v = l := by
  cases ob <;> by_cases hc : c <;> simp_all

theorem bind_ite_eq_none {α γ : Type*} (ob : Option α) (c : Prop) [Decidable c] (v : γ)
    (h : (ob.bind fun _ => if c then some v else none) = none) :
    ob = none ∨ ¬ c := by
  cases ob <;> by_cases hc : c <;> simp_all

theorem toStepRecord_posterior (handed : Option (Fin nO → ℝ))
    (hC : ∀ τ, τ ≤ H → ∀ o', 0 < x.gen.C.mass τ o')
    (hlive : ∃ p, 0 < x.gen.E.weight (pol p) ∧ (x.beliefUnder o (pol p) t.val).isSome)
    (hsettled : x.PrecisionSettled o β t.val) :
    (x.toStepRecord pol o t β act handed).PosteriorValid 0 := by
  have hFb : ∀ π, x.freeEnergy o π t.val ≠ ⊥ := fun π => x.freeEnergy_ne_bot o π t.val
  have hGb := fun π => x.expectedFreeEnergy_ne_bot pol o t hC π
  have h0b : ∀ π : Policy (Fin nU) H, (fun _ : Policy (Fin nU) H => (0 : EReal)) π ≠ ⊥ :=
    fun _ => by simp
  obtain ⟨p₀, he₀, hb₀⟩ := hlive
  have hw := fun π => x.weight_ne_zero_iff pol o t hC π
  have hv := fun π => x.priorWeight_ne_zero_iff pol o t hC π
  have hpost_pos : ∀ p, 0 < x.gen.E.weight (pol p) → (x.beliefUnder o (pol p) t.val).isSome →
      0 < (x.policyPosterior o β t.val (pol p)).toReal := fun p he hb =>
    PrecisionExists.toReal_posterior_pos β x.gen.E _ _ hFb hGb (pol p) ((hw _).mpr ⟨he, hb⟩)
  have hprior_pos : ∀ p, 0 < x.gen.E.weight (pol p) → (x.beliefUnder o (pol p) t.val).isSome →
      0 < (x.policyPrior o β t.val (pol p)).toReal := fun p he hb =>
    PrecisionExists.toReal_posterior_pos β x.gen.E _ _ h0b hGb (pol p) ((hv _).mpr ⟨he, hb⟩)
  have hpost_log : ∀ p, 0 < x.gen.E.weight (pol p) → (x.beliefUnder o (pol p) t.val).isSome →
      Real.log (x.policyPosterior o β t.val (pol p)).toReal = _ := fun p he hb =>
    PrecisionExists.log_toReal_posterior β x.gen.E _ _ hFb hGb (pol p) ((hw _).mpr ⟨he, hb⟩)
  have hprior_log : ∀ p, 0 < x.gen.E.weight (pol p) → (x.beliefUnder o (pol p) t.val).isSome →
      Real.log (x.policyPrior o β t.val (pol p)).toReal = _ := fun p he hb =>
    PrecisionExists.log_toReal_posterior β x.gen.E _ _ h0b hGb (pol p) ((hv _).mpr ⟨he, hb⟩)
  have hsum : ∑ π, (x.policyPosterior o β t.val π).toReal = 1 :=
    PrecisionExists.sum_toReal_posterior β x.gen.E _ _ hFb hGb ⟨pol p₀, (hw _).mpr ⟨he₀, hb₀⟩⟩
  have hsum0 : ∑ π, (x.policyPrior o β t.val π).toReal = 1 :=
    PrecisionExists.sum_toReal_posterior β x.gen.E _ _ h0b hGb ⟨pol p₀, (hv _).mpr ⟨he₀, hb₀⟩⟩
  refine
    { beta0_pos := x.betaPrior.beta_pos
      beta_pos := β.beta_pos
      habit_nonneg := fun p => x.gen.E.nonneg _
      posterior_dist := ⟨fun p => ENNReal.toReal_nonneg, ?_⟩
      prior_dist := ⟨fun p => ENNReal.toReal_nonneg, ?_⟩
      logPosterior_iff := ?_
      logPrior_iff := ?_
      posterior_none := ?_
      prior_none := ?_
      posterior_exp := ?_
      prior_exp := ?_
      posterior_odds := ?_
      prior_odds := ?_
      precision := ?_ }
  · show |∑ p, (x.policyPosterior o β t.val (pol p)).toReal - 1| ≤ 0
    rw [Equiv.sum_comp pol fun π => (x.policyPosterior o β t.val π).toReal, hsum]; simp
  · show |∑ p, (x.policyPrior o β t.val (pol p)).toReal - 1| ≤ 0
    rw [Equiv.sum_comp pol fun π => (x.policyPrior o β t.val π).toReal, hsum0]; simp
  · intro p
    unfold StepRecord.Live
    show ((x.beliefUnder o (pol p) t.val).bind fun _ =>
        if 0 < x.gen.E.weight (pol p) then
          some (Real.log (x.policyPosterior o β t.val (pol p)).toReal) else none).isSome ↔
      ((x.beliefUnder o (pol p) t.val).map fun _ =>
        (x.freeEnergy o (pol p) t.val).toReal).isSome ∧ 0 < x.gen.E.weight (pol p)
    cases x.beliefUnder o (pol p) t.val <;>
      by_cases he : 0 < x.gen.E.weight (pol p) <;> simp [he]
  · intro p
    unfold StepRecord.Live
    show ((x.beliefUnder o (pol p) t.val).bind fun _ =>
        if 0 < x.gen.E.weight (pol p) then
          some (Real.log (x.policyPrior o β t.val (pol p)).toReal) else none).isSome ↔
      ((x.beliefUnder o (pol p) t.val).map fun _ =>
        (x.freeEnergy o (pol p) t.val).toReal).isSome ∧ 0 < x.gen.E.weight (pol p)
    cases x.beliefUnder o (pol p) t.val <;>
      by_cases he : 0 < x.gen.E.weight (pol p) <;> simp [he]
  · intro p h
    show (x.policyPosterior o β t.val (pol p)).toReal = 0
    have hzero : PrecisionExists.weightOf (x.gen.E.weight (pol p))
        (x.freeEnergy o (pol p) t.val) (x.expectedFreeEnergy o (pol p) t.val) = 0 := by
      by_contra hne
      obtain ⟨he, hb⟩ := (hw _).mp hne
      rcases bind_ite_eq_none _ _ _ h with h1 | h1
      · rw [h1] at hb; exact absurd hb (by simp)
      · exact h1 he
    exact PrecisionExists.toReal_posterior_of_weight_zero β x.gen.E _ _ hFb hGb (pol p) hzero
  · intro p h
    show (x.policyPrior o β t.val (pol p)).toReal = 0
    have hzero : PrecisionExists.weightOf (x.gen.E.weight (pol p)) 0
        (x.expectedFreeEnergy o (pol p) t.val) = 0 := by
      by_contra hne
      obtain ⟨he, hb⟩ := (hv _).mp hne
      rcases bind_ite_eq_none _ _ _ h with h1 | h1
      · rw [h1] at hb; exact absurd hb (by simp)
      · exact h1 he
    exact PrecisionExists.toReal_posterior_of_weight_zero β x.gen.E _ _ h0b hGb (pol p) hzero
  · intro p l h
    obtain ⟨hb, he, rfl⟩ := bind_ite_eq_some _ _ _ _ h
    show Real.exp (Real.log (x.policyPosterior o β t.val (pol p)).toReal - 0) ≤
        (x.policyPosterior o β t.val (pol p)).toReal ∧
      (x.policyPosterior o β t.val (pol p)).toReal ≤
        Real.exp (Real.log (x.policyPosterior o β t.val (pol p)).toReal + 0)
    rw [sub_zero, add_zero, Real.exp_log (hpost_pos p he hb)]
    exact ⟨le_rfl, le_rfl⟩
  · intro p l h
    obtain ⟨hb, he, rfl⟩ := bind_ite_eq_some _ _ _ _ h
    show Real.exp (Real.log (x.policyPrior o β t.val (pol p)).toReal - 0) ≤
        (x.policyPrior o β t.val (pol p)).toReal ∧
      (x.policyPrior o β t.val (pol p)).toReal ≤
        Real.exp (Real.log (x.policyPrior o β t.val (pol p)).toReal + 0)
    rw [sub_zero, add_zero, Real.exp_log (hprior_pos p he hb)]
    exact ⟨le_rfl, le_rfl⟩
  · intro p q lp lq fp fq h1 h2 h3 h4
    obtain ⟨hbp, hep, rfl⟩ := bind_ite_eq_some _ _ _ _ h1
    obtain ⟨hbq, heq, rfl⟩ := bind_ite_eq_some _ _ _ _ h2
    have h3' : (x.beliefUnder o (pol p) t.val).map (fun _ =>
        (x.freeEnergy o (pol p) t.val).toReal) = some fp := h3
    have h4' : (x.beliefUnder o (pol q) t.val).map (fun _ =>
        (x.freeEnergy o (pol q) t.val).toReal) = some fq := h4
    obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.mp h3'
    obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.mp h4'
    show |Real.log (x.policyPosterior o β t.val (pol p)).toReal -
        Real.log (x.policyPosterior o β t.val (pol q)).toReal -
        ((Real.log (x.gen.E.weight (pol p)) - (x.freeEnergy o (pol p) t.val).toReal -
            (x.expectedFreeEnergy o (pol p) t.val).toReal / β.beta) -
          (Real.log (x.gen.E.weight (pol q)) - (x.freeEnergy o (pol q) t.val).toReal -
            (x.expectedFreeEnergy o (pol q) t.val).toReal / β.beta))| ≤ 0
    rw [hpost_log p hep hbp, hpost_log q heq hbq]
    simp
  · intro p q lp lq h1 h2
    obtain ⟨hbp, hep, rfl⟩ := bind_ite_eq_some _ _ _ _ h1
    obtain ⟨hbq, heq, rfl⟩ := bind_ite_eq_some _ _ _ _ h2
    show |Real.log (x.policyPrior o β t.val (pol p)).toReal -
        Real.log (x.policyPrior o β t.val (pol q)).toReal -
        ((Real.log (x.gen.E.weight (pol p)) - 0 -
            (x.expectedFreeEnergy o (pol p) t.val).toReal / β.beta) -
          (Real.log (x.gen.E.weight (pol q)) - 0 -
            (x.expectedFreeEnergy o (pol q) t.val).toReal / β.beta))| ≤ 0
    rw [hprior_log p hep hbp, hprior_log q heq hbq]
    simp
  · have h := hsettled
    unfold Trial.PrecisionSettled Trial.precisionError at h
    show |x.betaPrior.beta - β.beta + ∑ p, ((x.policyPosterior o β t.val (pol p)).toReal -
        (x.policyPrior o β t.val (pol p)).toReal) *
          (x.expectedFreeEnergy o (pol p) t.val).toReal| ≤ 0
    rw [Equiv.sum_comp pol fun π => ((x.policyPosterior o β t.val π).toReal -
        (x.policyPrior o β t.val π).toReal) * (x.expectedFreeEnergy o π t.val).toReal, h]
    simp

/-! ### Action -/

theorem beliefMass_toStepRecord (handed : Option (Fin nO → ℝ)) (p : Fin nP) (s : Fin nS) :
    (x.toStepRecord pol o t β act handed).beliefMass p s =
      match x.beliefUnder o (pol p) t.val with
      | some b => b.p s
      | none => 0 := by
  unfold StepRecord.beliefMass
  show (match (x.beliefUnder o (pol p) t.val).map (·.p) with
    | some b => b s
    | none => 0) = _
  cases x.beliefUnder o (pol p) t.val <;> rfl

/-- The record's action mass is `Turn`'s, as a real number. -/
theorem actionMass_toStepRecord (handed : Option (Fin nO → ℝ)) (ht : t.val < H)
    (u : Fin nU) :
    (x.toStepRecord pol o t β act handed).actionMass ht u =
      (x.actionMass o β t.val ht u).toReal := by
  unfold StepRecord.actionMass Trial.actionMass
  rw [ENNReal.toReal_sum (fun π _ => by
    split_ifs
    · exact PrecisionExists.extendedPolicyPosterior_ne_top _ _ _ _ _
    · exact ENNReal.zero_ne_top)]
  rw [← Equiv.sum_comp pol]
  refine Finset.sum_congr rfl fun p _ => ?_
  show (if pol p ⟨t.val, ht⟩ = u then (x.policyPosterior o β t.val (pol p)).toReal else 0) = _
  split_ifs <;> simp

theorem toStepRecord_action (handed : Option (Fin nO → ℝ)) (ht : t.val < H) (a : Fin nU)
    (hsel : x.Selects o β t.val ht a) :
    (x.toStepRecord pol o t β (some a) handed).ActionValid 0 where
  estimate := fun s => by
    simp only [beliefMass_toStepRecord]
    show |(∑ p, (x.policyPosterior o β t.val (pol p)).toReal *
        (match x.beliefUnder o (pol p) t.val with
         | some b => b.p s
         | none => 0)) -
      ∑ p, (x.policyPosterior o β t.val (pol p)).toReal *
        (match x.beliefUnder o (pol p) t.val with
         | some b => b.p s
         | none => 0)| ≤ 0
    simp
  action_iff := by
    show (some a).isSome ↔ t.val < H
    simp [ht]
  most := fun h a' ha u => by
    obtain rfl : a = a' := Option.some.inj ha
    rw [x.actionMass_toStepRecord pol o t β (some a) handed h u,
      x.actionMass_toStepRecord pol o t β (some a) handed h a, add_zero]
    refine ENNReal.toReal_mono ?_ (hsel u)
    unfold Trial.actionMass
    refine ENNReal.sum_ne_top.mpr fun π _ => ?_
    split_ifs
    · exact PrecisionExists.extendedPolicyPosterior_ne_top _ _ _ _ _
    · exact ENNReal.zero_ne_top

/-! ### What is handed down -/

/-- **What `Turn` predicts for the next step is what the record checks**:
`Trial.predictedOutcomeAt` on the outcomes observed, at the turn's
temperature, is the likelihood applied to the record's predicted next
state. -/
theorem predictedOutcomeAt_eq_record (handed : Option (Fin nO → ℝ)) (ht : t.val < H)
    (out : Fin H → TurnOutput (Fin nU)) (hβ : (out ⟨t.val, ht⟩).temperature = β)
    (o' : Fin nO) :
    x.predictedOutcomeAt x.gen.model.A x.gen.model.A_nonneg (pointStream o) out (t.val + 1) o' =
      ∑ s', (x.toStepRecord pol o t β act handed).A s' o' *
        (x.toStepRecord pol o t β act handed).predictedNext ht s' := by
  have hb : x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream o) =
      x.beliefUnder o := by
    funext π τ; exact x.softBeliefUnder_point o π τ
  have hF : x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream o) =
      x.freeEnergy o := by
    funext π τ; exact x.softFreeEnergy_point o π τ
  unfold Trial.predictedOutcomeAt
  refine Finset.sum_congr rfl fun s' _ => ?_
  congr 1
  show (∑ π : Policy (Fin nU) H,
      (if h : t.val < H then
        (x.posteriorFrom (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream o))
          (x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream o))
          (out ⟨t.val, h⟩).temperature t.val π).toReal
       else 0) *
      ∑ s'', x.gen.model.B (x.actionAt π t.val) s'' s' *
        x.softMass x.gen.model.A x.gen.model.A_nonneg (pointStream o) π t.val s'') = _
  simp only [dif_pos ht, hβ, Trial.softMass, hb, hF]
  unfold StepRecord.predictedNext
  rw [← Equiv.sum_comp pol]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [beliefMass_toStepRecord]
  congr 1
  refine Finset.sum_congr rfl fun s'' _ => ?_
  have hact : x.actionAt (pol p) t.val = pol p ⟨t.val, ht⟩ := policySeq_lt _ _ _ ht
  rw [hact]
  cases x.beliefUnder o (pol p) t.val <;> rfl

theorem toStepRecord_handedDown (ht : t.val < H) (out : Fin H → TurnOutput (Fin nU))
    (hβ : (out ⟨t.val, ht⟩).temperature = β) :
    (x.toStepRecord pol o t β act (some fun o' =>
      x.predictedOutcomeAt x.gen.model.A x.gen.model.A_nonneg (pointStream o) out
        (t.val + 1) o')).HandedDownValid 0 where
  handed_iff := by
    show (some _).isSome ↔ t.val < H
    simp [ht]
  handed_eq := fun h d hd o' => by
    have hd' : (some fun o' =>
      x.predictedOutcomeAt x.gen.model.A x.gen.model.A_nonneg (pointStream o) out
        (t.val + 1) o') = some d := hd
    obtain rfl := Option.some.inj hd'
    beta_reduce
    rw [x.predictedOutcomeAt_eq_record pol o t β act (some fun o' =>
      x.predictedOutcomeAt x.gen.model.A x.gen.model.A_nonneg (pointStream o) out
        (t.val + 1) o') ht out hβ o']
    simp
  first_iff := by
    show (if t.val = 0 then some fun o' => ∑ s, x.gen.model.A s o' * x.gen.model.q₀ s
      else none).isSome ↔ t.val = 0
    by_cases h0 : t.val = 0 <;> simp [h0]
  first_eq := fun d hd o' => by
    have hd' : (if t.val = 0 then some fun o' => ∑ s, x.gen.model.A s o' * x.gen.model.q₀ s
      else none) = some d := hd
    by_cases h0 : t.val = 0
    · simp only [h0, if_true, Option.some.injEq] at hd'
      subst hd'
      show |(∑ s, x.gen.model.A s o' * x.gen.model.q₀ s) -
        ∑ s, x.gen.model.A s o' * x.gen.model.q₀ s| ≤ 0
      simp
    · simp [h0] at hd'

/-! ### The record of a turn is valid -/

/-- **The record of turn `t`**, from a run's results: the temperature and
action of the turn, and what `Turn` predicts for the next step. -/
noncomputable def turnRecord (ht : t.val < H) (out : Fin H → TurnOutput (Fin nU)) :
    StepRecord nP nS nO nU H :=
  x.toStepRecord pol o t (out ⟨t.val, ht⟩).temperature (some (out ⟨t.val, ht⟩).action)
    (some fun o' =>
      x.predictedOutcomeAt x.gen.model.A x.gen.model.A_nonneg (pointStream o) out
        (t.val + 1) o')

/-- **The quantities `Turn` defines give a valid step record**, exactly
(tolerance 0), at any turn of a trial whose preferences are positive
distributions at the steps of the trial and in which some policy with
positive habit still has a belief. -/
theorem turnRecord_valid (ht : t.val < H) (out : Fin H → TurnOutput (Fin nU))
    (hy : x.Yields o t.val ht (out ⟨t.val, ht⟩))
    (hC : ∀ τ, τ ≤ H → (∀ o', 0 < x.gen.C.mass τ o') ∧ ∑ o', x.gen.C.mass τ o' = 1)
    (hlive : ∃ p, 0 < x.gen.E.weight (pol p) ∧ (x.beliefUnder o (pol p) t.val).isSome) :
    (x.turnRecord pol o t ht out).Valid 0 where
  model := x.toStepRecord_model pol o t _ _ _
  preference := x.toStepRecord_preference pol o t _ _ _ hC
  belief := x.toStepRecord_belief pol o t _ _ _
  g := x.toStepRecord_g pol o t _ _ _ fun τ hτ => (hC τ hτ).1
  posterior := x.toStepRecord_posterior pol o t _ _ _ (fun τ hτ => (hC τ hτ).1) hlive hy.1
  action := x.toStepRecord_action pol o t _ _ ht _ hy.2
  handedDown := x.toStepRecord_handedDown pol o t _ _ ht out rfl

/-! ### The last step -/

/-- **The record of the last step**, where no action remains: the temperature
is the starting one, there is no action and nothing is handed down. -/
noncomputable def lastRecord : StepRecord nP nS nO nU H :=
  x.toStepRecord pol o (Fin.last H) x.betaPrior none none

/-- **The last step of a trial has a valid record** at the starting
temperature. -/
theorem lastRecord_valid (hH : 0 < H)
    (hC : ∀ τ, τ ≤ H → (∀ o', 0 < x.gen.C.mass τ o') ∧ ∑ o', x.gen.C.mass τ o' = 1)
    (hlive : ∃ p, 0 < x.gen.E.weight (pol p) ∧ (x.beliefUnder o (pol p) H).isSome) :
    (x.lastRecord pol o).Valid 0 where
  model := x.toStepRecord_model pol o _ _ _ _
  preference := x.toStepRecord_preference pol o _ _ _ _ hC
  belief := x.toStepRecord_belief pol o _ _ _ _
  g := x.toStepRecord_g pol o _ _ _ _ fun τ hτ => (hC τ hτ).1
  posterior := x.toStepRecord_posterior pol o _ _ _ _ (fun τ hτ => (hC τ hτ).1) hlive
    ((x.precisionSettled_final o x.betaPrior).mpr rfl)
  action :=
    { estimate := fun s => by
        simp only [lastRecord, beliefMass_toStepRecord]
        show |(∑ p, (x.policyPosterior o x.betaPrior (Fin.last H).val (pol p)).toReal *
            (match x.beliefUnder o (pol p) (Fin.last H).val with
             | some b => b.p s
             | none => 0)) -
          ∑ p, (x.policyPosterior o x.betaPrior (Fin.last H).val (pol p)).toReal *
            (match x.beliefUnder o (pol p) (Fin.last H).val with
             | some b => b.p s
             | none => 0)| ≤ 0
        simp
      action_iff := by
        show (none : Option (Fin nU)).isSome ↔ (Fin.last H).val < H
        simp
      most := fun h => absurd h (by show ¬ (Fin.last H).val < H; simp) }
  handedDown :=
    { handed_iff := by
        show (none : Option (Fin nO → ℝ)).isSome ↔ (Fin.last H).val < H
        simp
      handed_eq := fun h => absurd h (by show ¬ (Fin.last H).val < H; simp)
      first_iff := by
        show (if (Fin.last H).val = 0 then
          some fun o' => ∑ s, x.gen.model.A s o' * x.gen.model.q₀ s else none).isSome ↔
            (Fin.last H).val = 0
        simp only [Fin.val_last]
        rw [if_neg (by omega)]
        simp
        omega
      first_eq := fun d hd => by
        have hd' : (if (Fin.last H).val = 0 then
          some fun o' => ∑ s, x.gen.model.A s o' * x.gen.model.q₀ s else none) = some d := hd
        simp only [Fin.val_last] at hd'
        rw [if_neg (by omega)] at hd'
        exact absurd hd' (by simp) }

end Trial

end DarkTower.AIF
