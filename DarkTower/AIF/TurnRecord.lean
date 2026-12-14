import DarkTower.AIF.StepRecord
import DarkTower.AIF.PrecisionExists
import DarkTower.AIF.Modalities
import DarkTower.AIF.ScaledLikelihood
import DarkTower.AIF.DeepTrial

/-!
# The quantities `Turn` defines give a valid step record

(Header written at the end; diagram queue DQ11.)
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

end Trial

end DarkTower.AIF
