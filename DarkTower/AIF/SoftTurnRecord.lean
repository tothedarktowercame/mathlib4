import DarkTower.AIF.TurnRecord
import DarkTower.AIF.RunRecord

/-!
# A step that reads a soft vector gives a valid step record

Diagram queue DQ11 (`futon2 wm-defproject.clj`); Joe, 2026-12-14: "Please
prove the soft step. Remember we need to eventually get to three levels!";
design read by claude-11 (whistle r45). `TurnRecord` proves that a step of
`Turn` that observed an outcome gives a valid `StepRecord`. A level with a
level below it does not observe an outcome: it reads a vector `ξ` through a
kernel `K` (`SoftPerception`). This module builds the record of such a step
and proves it valid for what was received (`StepRecord.ValidRcv (.soft …)`),
exactly (tolerance 0).

It is **generic in the kernel and the vector**: `K : Fin nS → Fin nΩ → ℝ`,
nonnegative, and `ξ : ℕ → Fin nΩ → ℝ`. So one theorem serves the top level of
two levels (`K` the upper likelihood composed with the link, `ξ` what the
lower run passed up) and a middle level of three, which reads soft vectors
from below in the same way. What a middle level is handed from above is its
first-state belief, which is the trial's own `D`, so nothing in the step
changes.

* `softVfe_of_update`: the free energy of a soft update is minus the
  logarithm of the soft evidence, from the census lemma
  `exactUpdate_minimises_vfe` with the soft likelihood as a one-outcome
  matrix.
* `Trial.softStepFreeEnergy_zero`, `softStepFreeEnergy_succ`,
  `softFreeEnergy_ne_bot`, `softFreeEnergy_ne_top_of_some`,
  `softFreeEnergy_eq_top_iff`: `Turn`'s facts about `F`, for soft
  perception.
* `Trial.softStepRecord`: the record of step `t`, from the soft quantities
  `Turn` defines (`softBeliefUnder`, `softFreeEnergy`, `gFrom`,
  `posteriorFrom`, `priorFrom`, `predictedOutcomeAt`). The proofs are
  `TurnRecord`'s, with the soft quantities in place of the hard ones.
* `Trial.softTurnRecord_validRcv`: **the record of a soft turn is valid for
  the soft vector it read**, for any outcome vector `ℓ` (a step's validity
  does not constrain `ℓ`; a trial's learning does).
* `Trial.softStepRecord_validAtStop`: the step at which a run stops, at its
  settled temperature.
* `Trial.softTurnRecord_validNothing`, `softStepRecord_validAtStop_nothing`:
  **a step that receives nothing** (`Received`: the zero vector). The soft
  likelihood of the zero vector is 1 in every state, so the belief is the
  prior and `F` is `F` before (`softStepRecord_beliefNothing`); the record is
  the soft record with the logarithm of the evidence left absent
  (`StepRecord.withoutLogEvidence`), as `BeliefValidNothing` asks.

## Declared

* **The hypothesis that some policy with positive habit still has a belief
  is on the run, not on the counts.** A kernel can have zero entries (a link
  ordinarily does), and then a soft vector can give every state evidence 0
  under every policy. Without the hypothesis `Turn`'s posterior has no
  normaliser. In the hard case with a likelihood read from counts it is
  proved (`TrialRecordOfRun`); here it is asked.
* **`StepRecord.obs` is an arbitrary outcome** (`ob`). It is not optional in
  `StepRecord`, and no clause of a soft step reads it (`RunRecord`,
  Declared).
* The soft likelihood is the specification's, `Π_ω K(s, ω)^ξ(ω)`
  (`softLikelihood`), which is what `StepRecord.likOf` now is for a soft
  vector.
* This is one step. That a stopped soft run gives a valid `TrialRecord`, and
  the record of several levels, are not proved here.
* `TurnRecord` and this module prove the same clauses twice, for hard and
  soft input. The hard step is the soft step read through `A` on a point
  vector (`softBeliefUnder_point`); deriving `TurnRecord` from this module is
  not done. The route: with `K = A` and `ξ` the point vector at `o`,
  `softLikelihood A ξ s = A s o` (`softLikelihood_point`).
-/

namespace DarkTower.AIF

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

set_option linter.unusedSectionVars false

/-! ## The free energy of a soft update -/

section SoftVfe

variable {S : Type*} [Fintype S] [DecidableEq S] {Ω : Type*} [Fintype Ω]

/-- A soft update is the census update with the soft likelihood as a
one-outcome matrix. -/
theorem softUpdate_eq_exactUpdate (K : S → Ω → ℝ) (ξ : Ω → ℝ) (B : S → S → ℝ) (p : S → ℝ) :
    softUpdate K ξ (predictedState B p) =
      exactUpdate (fun z (_ : Unit) => softLikelihood K ξ z) B () p := rfl

/-- **The free energy of a soft update is minus the logarithm of the soft
evidence.** -/
theorem softVfe_of_update (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω) (ξ : Ω → ℝ)
    (B : S → S → ℝ) (hB : ∀ s s', 0 ≤ B s s') (hB1 : ∀ s, ∑ s', B s s' = 1) (s : Belief S)
    {q : S → ℝ} (h : softUpdate K ξ (predictedState B s.p) = some q) :
    variationalFreeEnergy (fun z => softLikelihood K ξ z) (predictedState B s.p) q =
      ↑(-Real.log (softEvidence K ξ (predictedState B s.p))) := by
  have hL := softLikelihood_nonneg K ξ hK
  have hq0 := softUpdate_nonneg K ξ _ hK (predictedState_nonneg B s.p hB s.nonneg) h
  have hq1 := softUpdate_sum K ξ _ h
  have hne : softEvidence K ξ (predictedState B s.p) ≠ 0 := fun h0 => by
    unfold softUpdate at h
    rw [if_pos h0] at h
    exact absurd h (by simp)
  have hnn : 0 ≤ softEvidence K ξ (predictedState B s.p) :=
    Finset.sum_nonneg fun z _ => mul_nonneg (hL z) (predictedState_nonneg B s.p hB s.nonneg z)
  rw [softUpdate_eq_exactUpdate] at h
  exact (exactUpdate_minimises_vfe (fun z (_ : Unit) => softLikelihood K ξ z) B () s.p
    (fun z => hL z) hB hB1 s.nonneg s.sum_one (lt_of_le_of_ne hnn (Ne.symm hne)) q hq0 hq1).mpr h

theorem softBayes_eq_some (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (ξ : Ω → ℝ) (s q : Belief S)
    (h : softBayes K hK B hB ξ s = some q) :
    softUpdate K ξ (predictedState B s.p) = some q.p := by
  rw [← softBayes_p K hK B hB ξ s, h]; rfl

end SoftVfe

namespace Trial

section SoftF

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (x : Trial S O U T) {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ)
  (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ)

theorem softBeliefUnder_succ (π : Policy U T) (t : ℕ) {s : Belief S}
    (hs : x.softBeliefUnder K hK ξ π t = some s) :
    x.softBeliefUnder K hK ξ π (t + 1) =
      softBayes K hK (x.gen.model.B (x.actionAt π t)) (x.gen.model.B_nonneg _) (ξ (t + 1)) s := by
  simp [softBeliefUnder, hs]

theorem softBeliefUnder_none_succ (π : Policy U T) (t : ℕ)
    (h : x.softBeliefUnder K hK ξ π t = none) : x.softBeliefUnder K hK ξ π (t + 1) = none := by
  simp [softBeliefUnder, h]

theorem softBeliefUnder_some_of_succ (π : Policy U T) (t : ℕ) {s' : Belief S}
    (h : x.softBeliefUnder K hK ξ π (t + 1) = some s') :
    ∃ s, x.softBeliefUnder K hK ξ π t = some s := by
  cases hs : x.softBeliefUnder K hK ξ π t with
  | none => rw [x.softBeliefUnder_none_succ K hK ξ π t hs] at h; exact absurd h (by simp)
  | some s => exact ⟨s, rfl⟩

/-- The first summand of `F` on soft input is the surprise of the first
vector under `D`. -/
theorem softStepFreeEnergy_zero (π : Policy U T) {s' : Belief S}
    (hs' : x.softBeliefUnder K hK ξ π 0 = some s') :
    x.softStepFreeEnergy K hK ξ π 0 =
      ↑(-Real.log (softEvidence K (ξ 0)
        (predictedState noTransition (initialBeliefAsBelief x.gen.model).p))) := by
  simp only [softStepFreeEnergy, hs']
  exact softVfe_of_update K hK (ξ 0) noTransition noTransition_nonneg noTransition_rowsum
    (initialBeliefAsBelief x.gen.model) (softBayes_eq_some _ _ _ _ _ _ _ hs')

theorem softStepFreeEnergy_succ (π : Policy U T) (t : ℕ) {s s' : Belief S}
    (hs : x.softBeliefUnder K hK ξ π t = some s)
    (hs' : x.softBeliefUnder K hK ξ π (t + 1) = some s') :
    x.softStepFreeEnergy K hK ξ π (t + 1) =
      ↑(-Real.log (softEvidence K (ξ (t + 1))
        (predictedState (x.gen.model.B (x.actionAt π t)) s.p))) := by
  have hb : softBayes K hK (x.gen.model.B (x.actionAt π t)) (x.gen.model.B_nonneg _)
      (ξ (t + 1)) s = some s' := by
    rw [← x.softBeliefUnder_succ K hK ξ π t hs]; exact hs'
  simp only [softStepFreeEnergy, hs, hs']
  exact softVfe_of_update K hK (ξ (t + 1)) _ (x.gen.model.B_nonneg _) (x.gen.model.B_rowsum _) s
    (softBayes_eq_some _ _ _ _ _ _ _ hb)

theorem softStepFreeEnergy_ne_bot (π : Policy U T) (t : ℕ) :
    x.softStepFreeEnergy K hK ξ π t ≠ ⊥ := by
  cases t with
  | zero =>
    cases h : x.softBeliefUnder K hK ξ π 0 <;>
      simp [softStepFreeEnergy, h, variationalFreeEnergy_ne_bot]
  | succ t =>
    cases h1 : x.softBeliefUnder K hK ξ π t <;> cases h2 : x.softBeliefUnder K hK ξ π (t + 1) <;>
      simp [softStepFreeEnergy, h1, h2, variationalFreeEnergy_ne_bot]

theorem softFreeEnergy_ne_bot (π : Policy U T) (t : ℕ) : x.softFreeEnergy K hK ξ π t ≠ ⊥ := by
  induction t with
  | zero => exact x.softStepFreeEnergy_ne_bot K hK ξ π 0
  | succ t ih =>
    unfold softFreeEnergy
    exact EReal.add_ne_bot_iff.mpr ⟨ih, x.softStepFreeEnergy_ne_bot K hK ξ π (t + 1)⟩

theorem softStepFreeEnergy_of_none (π : Policy U T) (t : ℕ)
    (h : x.softBeliefUnder K hK ξ π t = none) : x.softStepFreeEnergy K hK ξ π t = ⊤ := by
  cases t with
  | zero => simp [softStepFreeEnergy, h]
  | succ t => simp [softStepFreeEnergy, h]

theorem softFreeEnergy_of_none (π : Policy U T) (t : ℕ)
    (h : x.softBeliefUnder K hK ξ π t = none) : x.softFreeEnergy K hK ξ π t = ⊤ := by
  cases t with
  | zero => exact x.softStepFreeEnergy_of_none K hK ξ π 0 h
  | succ t =>
    unfold softFreeEnergy
    rw [x.softStepFreeEnergy_of_none K hK ξ π (t + 1) h]
    exact EReal.add_top_of_ne_bot (x.softFreeEnergy_ne_bot K hK ξ π t)

/-- A policy that still has a soft belief at `t` has finite `F`. -/
theorem softFreeEnergy_ne_top_of_some (π : Policy U T) (t : ℕ) :
    ∀ {s : Belief S}, x.softBeliefUnder K hK ξ π t = some s → x.softFreeEnergy K hK ξ π t ≠ ⊤ := by
  induction t with
  | zero =>
    intro s hs
    change x.softStepFreeEnergy K hK ξ π 0 ≠ ⊤
    rw [x.softStepFreeEnergy_zero K hK ξ π hs]
    exact EReal.coe_ne_top _
  | succ t ih =>
    intro s' hs'
    obtain ⟨s, hs⟩ := x.softBeliefUnder_some_of_succ K hK ξ π t hs'
    unfold softFreeEnergy
    rw [x.softStepFreeEnergy_succ K hK ξ π t hs hs']
    exact EReal.add_ne_top (ih hs) (EReal.coe_ne_top _)

/-- **`F = ⊤` exactly when the policy has been ruled out by what was read.** -/
theorem softFreeEnergy_eq_top_iff (π : Policy U T) (t : ℕ) :
    x.softFreeEnergy K hK ξ π t = ⊤ ↔ x.softBeliefUnder K hK ξ π t = none := by
  constructor
  · intro h
    cases hs : x.softBeliefUnder K hK ξ π t with
    | none => rfl
    | some s => exact absurd h (x.softFreeEnergy_ne_top_of_some K hK ξ π t hs)
  · exact x.softFreeEnergy_of_none K hK ξ π t

end SoftF

end Trial

namespace Trial

variable {nP nS nO nU H : ℕ} (x : Trial (Fin nS) (Fin nO) (Fin nU) H)
  (pol : Fin nP ≃ Policy (Fin nU) H) {nΩ : ℕ} (K : Fin nS → Fin nΩ → ℝ)
  (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Fin nΩ → ℝ) (ob : Fin nO) (t : Fin (H + 1))
  (β : PolicyTemperature) (act : Option (Fin nU))

/-- Each policy's belief before the observation at step `t`. -/
noncomputable def softRecPrior (p : Fin nP) : Option (Fin nS → ℝ) :=
  match t.val with
  | 0 => some x.gen.model.q₀
  | k + 1 => (x.softBeliefUnder K hK ξ (pol p) k).map fun b =>
      predictedState (x.gen.model.B (x.actionAt (pol p) k)) b.p

/-- `F` of each policy before step `t`. -/
noncomputable def softRecFBefore (p : Fin nP) : Option ℝ :=
  match t.val with
  | 0 => some 0
  | k + 1 => (x.softBeliefUnder K hK ξ (pol p) k).map fun _ => (x.softFreeEnergy K hK ξ (pol p) k).toReal

/-- The record of step `t` with the terms of `G` left at 0; `softStepRecord`
fills them in from this record's own rollout. -/
noncomputable def softBaseRecord : StepRecord nP nS nO nU H where
  step := t
  A := x.gen.model.A
  B := x.gen.model.B
  D := x.gen.model.q₀
  W := x.novelty
  C := fun τ => x.gen.C.mass τ.val
  E := fun p => ⟨x.gen.E.weight (pol p), .computed⟩
  beta0 := x.betaPrior.beta
  policy := fun p => pol p
  obs := ob
  priorUnder := x.softRecPrior pol K hK ξ t
  FBefore := x.softRecFBefore pol K hK ξ t
  logEvidence := fun p =>
    (x.softBeliefUnder K hK ξ (pol p) t.val).bind fun _ =>
      (x.softRecPrior pol K hK ξ t p).map fun pr => Real.log (∑ s, softLikelihood K (ξ t.val) s * pr s)
  belief := fun p => (x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p)
  F := fun p => ⟨(x.softBeliefUnder K hK ξ (pol p) t.val).map fun _ =>
    (x.softFreeEnergy K hK ξ (pol p) t.val).toReal, .computed⟩
  risk := fun _ => ⟨0, .computed⟩
  ambiguity := fun _ => ⟨0, .computed⟩
  novelty := fun _ => ⟨0, .computed⟩
  G := fun p => (x.gFrom (x.softBeliefUnder K hK ξ) (pol p) t.val).toReal
  logPosterior := fun p =>
    (x.softBeliefUnder K hK ξ (pol p) t.val).bind fun _ =>
      if 0 < x.gen.E.weight (pol p) then
        some (Real.log (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal)
      else none
  posterior := fun p => (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal
  logPrior := fun p =>
    (x.softBeliefUnder K hK ξ (pol p) t.val).bind fun _ =>
      if 0 < x.gen.E.weight (pol p) then
        some (Real.log (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal)
      else none
  policyPrior := fun p => (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal
  beta := β.beta
  stateEstimate := fun s => ∑ p, (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal *
    (match x.softBeliefUnder K hK ξ (pol p) t.val with
     | some b => b.p s
     | none => 0)
  action := act
  handedDown := none
  handedFirst := if t.val = 0 then some fun o' => ∑ s, x.gen.model.A s o' * x.gen.model.q₀ s
    else none

/-- **The record of step `t` of a trial**, from the quantities `Turn` defines:
the temperature `β` and the action `act` are those of the turn's result, and
`handed` is what was handed down. -/
noncomputable def softStepRecord (handed : Option (Fin nO → ℝ)) : StepRecord nP nS nO nU H :=
  let r := x.softBaseRecord pol K hK ξ ob t β act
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
theorem soft_predState_eq_rollout (p : Fin nP) (b : Belief (Fin nS)) (ht : t.val < H) :
    ∀ k, k ≤ H - t.val → ∀ s,
      (x.softBaseRecord pol K hK ξ ob t β act).predState p b.p k s =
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
    have hstep : (x.softBaseRecord pol K hK ξ ob t β act).step.val + k < H := hlt
    rw [dif_pos hstep]
    refine Finset.sum_congr rfl fun s₀ _ => ?_
    rw [ih (by omega) s₀, policySeq_lt _ _ k hk', mul_comm]
    rfl

/-- The outcome the record predicts is the planning model's. -/
theorem soft_predOutcome_eq (p : Fin nP) (b : Belief (Fin nS)) (ht : t.val < H) (k : ℕ)
    (hk : k ≤ H - t.val) (o' : Fin nO) :
    (x.softBaseRecord pol K hK ξ ob t β act).predOutcome p b.p k o' =
      predictedOutcome (planningModel x.gen.model b)
        (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy (pol p) t.val)) k o' := by
  unfold StepRecord.predOutcome predictedOutcome
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [x.soft_predState_eq_rollout pol K hK ξ ob t β act p b ht k hk s, mul_comm]
  rfl

theorem soft_riskOf_eq (p : Fin nP) (b : Belief (Fin nS)) (ht : t.val < H) :
    (x.softBaseRecord pol K hK ξ ob t β act).riskOf p b.p =
      ∑ τ : Fin (H - t.val), ∑ o',
        predictedOutcome (planningModel x.gen.model b)
            (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy (pol p) t.val)) (τ.val + 1) o' *
          Real.log (predictedOutcome (planningModel x.gen.model b)
            (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy (pol p) t.val)) (τ.val + 1) o' /
            (x.gen.C.shift t.val).mass (τ.val + 1) o') := by
  unfold StepRecord.riskOf
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun o' _ => ?_
  rw [x.soft_predOutcome_eq pol K hK ξ ob t β act p b ht (k.val + 1) (by have hk : k.val < H - t.val := k.isLt; omega) o']
  rfl

theorem soft_ambiguityOf_eq (p : Fin nP) (b : Belief (Fin nS)) (ht : t.val < H) :
    (x.softBaseRecord pol K hK ξ ob t β act).ambiguityOf p b.p =
      ∑ τ : Fin (H - t.val),
        stepAmbiguity (planningModel x.gen.model b)
          (policySeq (Nat.sub_pos_of_lt ht) (restOfPolicy (pol p) t.val)) (τ.val + 1) := by
  unfold StepRecord.ambiguityOf stepAmbiguity rowEntropy
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [x.soft_predState_eq_rollout pol K hK ξ ob t β act p b ht (k.val + 1) (by have hk : k.val < H - t.val := k.isLt; omega) s]
  rfl

theorem soft_noveltyOf_eq (p : Fin nP) (b : Belief (Fin nS)) (ht : t.val < H) :
    (x.softBaseRecord pol K hK ξ ob t β act).noveltyOf p b.p = x.noveltyFrom b (pol p) t.val ht := by
  unfold StepRecord.noveltyOf Trial.noveltyFrom Trial.noveltyStep
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  rw [x.soft_predState_eq_rollout pol K hK ξ ob t β act p b ht (k.val + 1) (by have hk : k.val < H - t.val := k.isLt; omega) s]
  rfl

/-- **`Turn`'s `G` as a real number**, against preferences that are positive
at the steps of the trial: risk plus ambiguity less novelty, in the record's
form. -/
theorem soft_expectedFreeEnergy_eq_record (hC : ∀ τ, τ ≤ H → ∀ o', 0 < x.gen.C.mass τ o')
    (p : Fin nP) (b : Belief (Fin nS)) (hb : x.softBeliefUnder K hK ξ (pol p) t.val = some b) :
    x.gFrom (x.softBeliefUnder K hK ξ) (pol p) t.val =
      ↑((x.softBaseRecord pol K hK ξ ob t β act).riskOf p b.p +
          (x.softBaseRecord pol K hK ξ ob t β act).ambiguityOf p b.p -
          (x.softBaseRecord pol K hK ξ ob t β act).noveltyOf p b.p) := by
  unfold Trial.gFrom
  rw [hb]
  by_cases ht : t.val < H
  · simp only [dif_pos ht]
    rw [x.soft_riskOf_eq pol K hK ξ ob t β act p b ht, x.soft_ambiguityOf_eq pol K hK ξ ob t β act p b ht,
      x.soft_noveltyOf_eq pol K hK ξ ob t β act p b ht, EReal.coe_sub]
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
    haveI : IsEmpty (Fin (H - (x.softBaseRecord pol K hK ξ ob t β act).step.val)) := by
      have : H - t.val = 0 := by have := t.isLt; omega
      show IsEmpty (Fin (H - t.val))
      rw [this]; infer_instance
    simp [StepRecord.riskOf, StepRecord.ambiguityOf, StepRecord.noveltyOf]

/-! ### The model and the preferences -/

theorem softStepRecord_model (handed : Option (Fin nO → ℝ)) :
    (x.softStepRecord pol K hK ξ ob t β act handed).ModelValid 0 := by
  refine ⟨fun s => ⟨x.gen.model.A_nonneg s, ?_⟩, fun u s => ⟨x.gen.model.B_nonneg u s, ?_⟩,
    ⟨x.gen.model.q₀_nonneg, ?_⟩, fun o' s => x.novelty_nonneg o' s⟩
  · show |∑ i, x.gen.model.A s i - 1| ≤ 0
    rw [x.gen.model.A_colsum s]; simp
  · show |∑ i, x.gen.model.B u s i - 1| ≤ 0
    rw [x.gen.model.B_rowsum u s]; simp
  · show |∑ i, x.gen.model.q₀ i - 1| ≤ 0
    rw [x.gen.model.q₀_sum]; simp

theorem softStepRecord_preference (handed : Option (Fin nO → ℝ))
    (hC : ∀ τ, τ ≤ H → (∀ o', 0 < x.gen.C.mass τ o') ∧ ∑ o', x.gen.C.mass τ o' = 1) :
    (x.softStepRecord pol K hK ξ ob t β act handed).PreferenceValid 0 := by
  intro τ
  have h := hC τ.val (Nat.le_of_lt_succ τ.isLt)
  refine ⟨⟨fun o' => (h.1 o').le, ?_⟩, h.1⟩
  show |∑ i, x.gen.C.mass τ.val i - 1| ≤ 0
  rw [h.2]; simp


/-! ### Belief and F -/

/-- The evidence a prior gives what was read at step `t`. -/
noncomputable def softRecEvidence (pr : Fin nS → ℝ) : ℝ :=
  ∑ s, softLikelihood K (ξ t.val) s * pr s

theorem soft_map_p (B : Fin nS → Fin nS → ℝ) (hB : ∀ s s', 0 ≤ B s s') (ζ : Fin nΩ → ℝ)
    (b : Belief (Fin nS)) :
    (softBayes K hK B hB ζ b).map (·.p) =
      if ∑ z, softLikelihood K ζ z * predictedState B b.p z = 0 then none
      else some fun z => softLikelihood K ζ z * predictedState B b.p z /
        ∑ z', softLikelihood K ζ z' * predictedState B b.p z' := by
  rw [softBayes_p]
  rfl

/-- **The soft belief at step `t` is the Bayes update of the recorded
prior** on the soft likelihood. -/
theorem soft_belief_of_prior (p : Fin nP) :
    (x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p) =
      match x.softRecPrior pol K hK ξ t p with
      | some pr =>
        if softRecEvidence K ξ t pr = 0 then none
        else some fun z => softLikelihood K (ξ t.val) z * pr z / softRecEvidence K ξ t pr
      | none => none := by
  obtain ⟨tv, htv⟩ := t
  cases tv with
  | zero =>
    show (softBayes K hK noTransition noTransition_nonneg (ξ 0)
      (initialBeliefAsBelief x.gen.model)).map (·.p) = _
    rw [soft_map_p]
    simp only [softRecPrior, softRecEvidence]
    have : predictedState noTransition (initialBeliefAsBelief x.gen.model).p = x.gen.model.q₀ :=
      predictedState_noTransition _
    rw [this]
  | succ k =>
    simp only [softRecPrior, softRecEvidence]
    cases hb : x.softBeliefUnder K hK ξ (pol p) k with
    | none =>
      rw [x.softBeliefUnder_none_succ K hK ξ (pol p) k hb]
      rfl
    | some b =>
      rw [x.softBeliefUnder_succ K hK ξ (pol p) k hb, soft_map_p]
      rfl

theorem softRecPrior_zero (h : t.val = 0) (p : Fin nP) :
    x.softRecPrior pol K hK ξ t p = some x.gen.model.q₀ := by
  obtain ⟨tv, htv⟩ := t
  obtain rfl : tv = 0 := h
  rfl

theorem softRecFBefore_zero (h : t.val = 0) (p : Fin nP) :
    x.softRecFBefore pol K hK ξ t p = some 0 := by
  obtain ⟨tv, htv⟩ := t
  obtain rfl : tv = 0 := h
  rfl

theorem softRecPrior_isSome_iff (p : Fin nP) :
    (x.softRecPrior pol K hK ξ t p).isSome ↔ (x.softRecFBefore pol K hK ξ t p).isSome := by
  obtain ⟨tv, htv⟩ := t
  cases tv with
  | zero => simp [softRecPrior, softRecFBefore]
  | succ k => simp [softRecPrior, softRecFBefore]

/-- A recorded prior is a distribution. -/
theorem softRecPrior_dist (p : Fin nP) {pr : Fin nS → ℝ}
    (h : x.softRecPrior pol K hK ξ t p = some pr) : (∀ s, 0 ≤ pr s) ∧ ∑ s, pr s = 1 := by
  obtain ⟨tv, htv⟩ := t
  cases tv with
  | zero =>
    simp only [softRecPrior, Option.some.injEq] at h
    subst h
    exact ⟨x.gen.model.q₀_nonneg, x.gen.model.q₀_sum⟩
  | succ k =>
    simp only [softRecPrior, Option.map_eq_some_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    exact ⟨fun s => predictedState_nonneg _ _ (x.gen.model.B_nonneg _) b.nonneg s,
      predictedState_sum _ _ (x.gen.model.B_rowsum _) b.sum_one⟩

theorem softRecEvidence_nonneg (p : Fin nP) {pr : Fin nS → ℝ}
    (h : x.softRecPrior pol K hK ξ t p = some pr) : 0 ≤ softRecEvidence K ξ t pr :=
  Finset.sum_nonneg fun s _ =>
    mul_nonneg (softLikelihood_nonneg K _ hK s) ((x.softRecPrior_dist pol K hK ξ t p h).1 s)

/-- Where a policy has a soft belief at step `t`, it had a prior, the prior
gave what was read positive evidence, and the belief is the Bayes update. -/
theorem soft_belief_spec (p : Fin nP) {b : Belief (Fin nS)}
    (hb : x.softBeliefUnder K hK ξ (pol p) t.val = some b) :
    ∃ pr, x.softRecPrior pol K hK ξ t p = some pr ∧ 0 < softRecEvidence K ξ t pr ∧
      b.p = fun z => softLikelihood K (ξ t.val) z * pr z / softRecEvidence K ξ t pr := by
  have h := x.soft_belief_of_prior pol K hK ξ t p
  rw [hb] at h
  cases hpr : x.softRecPrior pol K hK ξ t p with
  | none => rw [hpr] at h; exact absurd h (by simp)
  | some pr =>
    rw [hpr] at h
    by_cases hz : softRecEvidence K ξ t pr = 0
    · simp [hz] at h
    · simp only [hz, if_false, Option.map_some, Option.some.injEq] at h
      exact ⟨pr, rfl, lt_of_le_of_ne (x.softRecEvidence_nonneg pol K hK ξ t p hpr) (Ne.symm hz), h⟩

theorem soft_belief_isSome_of_prior (p : Fin nP) {pr : Fin nS → ℝ}
    (hpr : x.softRecPrior pol K hK ξ t p = some pr) (hpos : 0 < softRecEvidence K ξ t pr) :
    (x.softBeliefUnder K hK ξ (pol p) t.val).isSome := by
  have h := x.soft_belief_of_prior pol K hK ξ t p
  rw [hpr] at h
  simp only [if_neg hpos.ne'] at h
  cases hb : x.softBeliefUnder K hK ξ (pol p) t.val with
  | none => rw [hb] at h; exact absurd h (by simp)
  | some b => rfl

/-- **`F` at step `t` is `F` before less the logarithm of the soft
evidence.** -/
theorem soft_freeEnergy_toReal_step (p : Fin nP) {b : Belief (Fin nS)}
    (hb : x.softBeliefUnder K hK ξ (pol p) t.val = some b) {pr : Fin nS → ℝ} {fb : ℝ}
    (hpr : x.softRecPrior pol K hK ξ t p = some pr)
    (hfb : x.softRecFBefore pol K hK ξ t p = some fb) :
    (x.softFreeEnergy K hK ξ (pol p) t.val).toReal =
      fb - Real.log (softRecEvidence K ξ t pr) := by
  obtain ⟨tv, htv⟩ := t
  cases tv with
  | zero =>
    simp only [softRecPrior, Option.some.injEq] at hpr
    simp only [softRecFBefore, Option.some.injEq] at hfb
    subst hpr; subst hfb
    show (x.softStepFreeEnergy K hK ξ (pol p) 0).toReal = _
    rw [x.softStepFreeEnergy_zero K hK ξ (pol p) hb, EReal.toReal_coe, zero_sub,
      predictedState_noTransition]
    rfl
  | succ k =>
    obtain ⟨b0, hb0⟩ := x.softBeliefUnder_some_of_succ K hK ξ (pol p) k hb
    simp only [softRecPrior, hb0, Option.map_some, Option.some.injEq] at hpr
    simp only [softRecFBefore, hb0, Option.map_some, Option.some.injEq] at hfb
    subst hpr; subst hfb
    show (x.softFreeEnergy K hK ξ (pol p) k + x.softStepFreeEnergy K hK ξ (pol p) (k + 1)).toReal = _
    rw [x.softStepFreeEnergy_succ K hK ξ (pol p) k hb0 hb,
      EReal.toReal_add (x.softFreeEnergy_ne_top_of_some K hK ξ (pol p) k hb0)
        (x.softFreeEnergy_ne_bot K hK ξ (pol p) k) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe, ← sub_eq_add_neg]
    rfl


theorem softStepRecord_belief (handed : Option (Fin nO → ℝ)) :
    (x.softStepRecord pol K hK ξ ob t β act handed).BeliefValidWith
      (fun s => softLikelihood K (ξ t.val) s) 0 where
  first := fun h0 p => ⟨x.softRecPrior_zero pol K hK ξ t h0 p, x.softRecFBefore_zero pol K hK ξ t h0 p⟩
  prior_iff := fun p => x.softRecPrior_isSome_iff pol K hK ξ t p
  prior_dist := fun p pr h => by
    obtain ⟨h1, h2⟩ := x.softRecPrior_dist pol K hK ξ t p h
    exact ⟨h1, by rw [h2]; simp⟩
  belief_iff := fun p => by
    show ((x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p)).isSome ↔
      ∃ pr, x.softRecPrior pol K hK ξ t p = some pr ∧ 0 < softRecEvidence K ξ t pr
    constructor
    · intro h
      rw [Option.isSome_map] at h
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨pr, h1, h2, -⟩ := x.soft_belief_spec pol K hK ξ t p hb
      exact ⟨pr, h1, h2⟩
    · rintro ⟨pr, h1, h2⟩
      rw [Option.isSome_map]
      exact x.soft_belief_isSome_of_prior pol K hK ξ t p h1 h2
  belief_dist := fun p b h => by
    have h' : (x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p) = some b := h
    obtain ⟨b', -, rfl⟩ := Option.map_eq_some_iff.mp h'
    exact ⟨b'.nonneg, by rw [b'.sum_one]; simp⟩
  bayes := fun p pr b hpr hb s => by
    have h' : (x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p) = some b := hb
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨pr', h1, -, h3⟩ := x.soft_belief_spec pol K hK ξ t p hb'
    have hpr' : x.softRecPrior pol K hK ξ t p = some pr := hpr
    obtain rfl : pr' = pr := Option.some.inj (h1.symm.trans hpr')
    show |b'.p s - softLikelihood K (ξ t.val) s * pr' s / softRecEvidence K ξ t pr'| ≤ 0
    rw [h3]; simp
  zero_iff := fun p pr b hpr hb s => by
    have h' : (x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p) = some b := hb
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨pr', h1, h2, h3⟩ := x.soft_belief_spec pol K hK ξ t p hb'
    have hpr' : x.softRecPrior pol K hK ξ t p = some pr := hpr
    obtain rfl : pr' = pr := Option.some.inj (h1.symm.trans hpr')
    show b'.p s = 0 ↔ softLikelihood K (ξ t.val) s * pr' s = 0
    rw [h3]
    simp [div_eq_zero_iff, h2.ne']
  F_iff := fun p => by
    show ((x.softBeliefUnder K hK ξ (pol p) t.val).map _).isSome ↔
      ((x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p)).isSome
    simp [Option.isSome_map]
  logEvidence_iff := fun p => by
    show ((x.softBeliefUnder K hK ξ (pol p) t.val).bind fun _ =>
        (x.softRecPrior pol K hK ξ t p).map fun pr =>
          Real.log (∑ s, softLikelihood K (ξ t.val) s * pr s)).isSome ↔
      ((x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p)).isSome
    cases hb : x.softBeliefUnder K hK ξ (pol p) t.val with
    | none => simp
    | some b =>
      obtain ⟨pr, h1, -, -⟩ := x.soft_belief_spec pol K hK ξ t p hb
      simp [h1]
  logEvidence_eq := fun p pr l hpr hl => by
    have hpr' : x.softRecPrior pol K hK ξ t p = some pr := hpr
    have hl' : ((x.softBeliefUnder K hK ξ (pol p) t.val).bind fun _ =>
        (x.softRecPrior pol K hK ξ t p).map fun pr =>
          Real.log (∑ s, softLikelihood K (ξ t.val) s * pr s)) = some l := hl
    obtain ⟨b, hb, hl''⟩ := Option.bind_eq_some_iff.mp hl'
    obtain ⟨pr', h1, h2, -⟩ := x.soft_belief_spec pol K hK ξ t p hb
    obtain rfl : pr' = pr := Option.some.inj (h1.symm.trans hpr')
    rw [hpr'] at hl''
    simp only [Option.map_some, Option.some.injEq] at hl''
    subst hl''
    show Real.exp (Real.log (softRecEvidence K ξ t pr') - 0) ≤ softRecEvidence K ξ t pr' ∧
      softRecEvidence K ξ t pr' ≤ Real.exp (Real.log (softRecEvidence K ξ t pr') + 0)
    rw [sub_zero, add_zero, Real.exp_log h2]
    exact ⟨le_rfl, le_rfl⟩
  F_eq := fun p f fb l hf hfb hl => by
    have hf' : (x.softBeliefUnder K hK ξ (pol p) t.val).map (fun _ =>
        (x.softFreeEnergy K hK ξ (pol p) t.val).toReal) = some f := hf
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hf'
    obtain ⟨pr, h1, -, -⟩ := x.soft_belief_spec pol K hK ξ t p hb
    have hl' : ((x.softBeliefUnder K hK ξ (pol p) t.val).bind fun _ =>
        (x.softRecPrior pol K hK ξ t p).map fun pr =>
          Real.log (∑ s, softLikelihood K (ξ t.val) s * pr s)) = some l := hl
    rw [hb, h1] at hl'
    simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hl'
    subst hl'
    have hfb' : x.softRecFBefore pol K hK ξ t p = some fb := hfb
    rw [x.soft_freeEnergy_toReal_step pol K hK ξ t p hb h1 hfb']
    show |fb - Real.log (softRecEvidence K ξ t pr) - (fb - Real.log (softRecEvidence K ξ t pr))| ≤ 0
    simp

/-! ### Expected free energy -/

/-- Filling in the terms of `G` does not change the rollout. -/
theorem softStepRecord_predState (handed : Option (Fin nO → ℝ)) (p : Fin nP)
    (b : Fin nS → ℝ) : ∀ k s,
      (x.softStepRecord pol K hK ξ ob t β act handed).predState p b k s =
        (x.softBaseRecord pol K hK ξ ob t β act).predState p b k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    unfold StepRecord.predState
    by_cases h : t.val + k < H
    · rw [dif_pos (show (x.softStepRecord pol K hK ξ ob t β act handed).step.val + k < H from h),
        dif_pos (show (x.softBaseRecord pol K hK ξ ob t β act).step.val + k < H from h)]
      exact Finset.sum_congr rfl fun s₀ _ => by rw [ih s₀]; rfl
    · rw [dif_neg (show ¬ (x.softStepRecord pol K hK ξ ob t β act handed).step.val + k < H from h),
        dif_neg (show ¬ (x.softBaseRecord pol K hK ξ ob t β act).step.val + k < H from h)]
      exact ih s

theorem softStepRecord_riskOf (handed : Option (Fin nO → ℝ)) (p : Fin nP) (b : Fin nS → ℝ) :
    (x.softStepRecord pol K hK ξ ob t β act handed).riskOf p b =
      (x.softBaseRecord pol K hK ξ ob t β act).riskOf p b := by
  unfold StepRecord.riskOf StepRecord.predOutcome
  simp only [softStepRecord_predState]
  rfl

theorem softStepRecord_ambiguityOf (handed : Option (Fin nO → ℝ)) (p : Fin nP)
    (b : Fin nS → ℝ) :
    (x.softStepRecord pol K hK ξ ob t β act handed).ambiguityOf p b =
      (x.softBaseRecord pol K hK ξ ob t β act).ambiguityOf p b := by
  unfold StepRecord.ambiguityOf
  simp only [softStepRecord_predState]
  rfl

theorem softStepRecord_noveltyOf (handed : Option (Fin nO → ℝ)) (p : Fin nP)
    (b : Fin nS → ℝ) :
    (x.softStepRecord pol K hK ξ ob t β act handed).noveltyOf p b =
      (x.softBaseRecord pol K hK ξ ob t β act).noveltyOf p b := by
  unfold StepRecord.noveltyOf
  simp only [softStepRecord_predState]
  rfl

theorem softStepRecord_g (handed : Option (Fin nO → ℝ))
    (hC : ∀ τ, τ ≤ H → ∀ o', 0 < x.gen.C.mass τ o') :
    (x.softStepRecord pol K hK ξ ob t β act handed).GValid 0 where
  risk_eq := fun p b hb => by
    have hb' : (x.softBaseRecord pol K hK ξ ob t β act).belief p = some b := hb
    rw [x.softStepRecord_riskOf pol K hK ξ ob t β act handed p b]
    show |(match (x.softBaseRecord pol K hK ξ ob t β act).belief p with
      | some b => (x.softBaseRecord pol K hK ξ ob t β act).riskOf p b
      | none => 0) - (x.softBaseRecord pol K hK ξ ob t β act).riskOf p b| ≤ 0 * β.beta
    rw [hb']; simp
  ambiguity_eq := fun p b hb => by
    have hb' : (x.softBaseRecord pol K hK ξ ob t β act).belief p = some b := hb
    rw [x.softStepRecord_ambiguityOf pol K hK ξ ob t β act handed p b]
    show |(match (x.softBaseRecord pol K hK ξ ob t β act).belief p with
      | some b => (x.softBaseRecord pol K hK ξ ob t β act).ambiguityOf p b
      | none => 0) - (x.softBaseRecord pol K hK ξ ob t β act).ambiguityOf p b| ≤ 0 * β.beta
    rw [hb']; simp
  novelty_eq := fun p b hb => by
    have hb' : (x.softBaseRecord pol K hK ξ ob t β act).belief p = some b := hb
    rw [x.softStepRecord_noveltyOf pol K hK ξ ob t β act handed p b]
    show |(match (x.softBaseRecord pol K hK ξ ob t β act).belief p with
      | some b => (x.softBaseRecord pol K hK ξ ob t β act).noveltyOf p b
      | none => 0) - (x.softBaseRecord pol K hK ξ ob t β act).noveltyOf p b| ≤ 0 * β.beta
    rw [hb']; simp
  sum_eq := fun p hb => by
    have hb' : ((x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p)).isSome := hb
    rw [Option.isSome_map] at hb'
    obtain ⟨b, hb''⟩ := Option.isSome_iff_exists.mp hb'
    have hbase : (x.softBaseRecord pol K hK ξ ob t β act).belief p = some b.p := by
      show (x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p) = some b.p
      rw [hb'']; rfl
    show |(x.gFrom (x.softBeliefUnder K hK ξ) (pol p) t.val).toReal -
      ((match (x.softBaseRecord pol K hK ξ ob t β act).belief p with
          | some b => (x.softBaseRecord pol K hK ξ ob t β act).riskOf p b
          | none => 0) +
        (match (x.softBaseRecord pol K hK ξ ob t β act).belief p with
          | some b => (x.softBaseRecord pol K hK ξ ob t β act).ambiguityOf p b
          | none => 0) -
        (match (x.softBaseRecord pol K hK ξ ob t β act).belief p with
          | some b => (x.softBaseRecord pol K hK ξ ob t β act).noveltyOf p b
          | none => 0))| ≤ 0 * β.beta
    rw [hbase, x.soft_expectedFreeEnergy_eq_record pol K hK ξ ob t β act hC p b hb'', EReal.toReal_coe]
    simp
  novelty_zero := fun _ _ h => by cases h
  ambiguity_zero := fun _ _ h => by cases h

end Trial

namespace Trial

variable {nP nS nO nU H : ℕ} (x : Trial (Fin nS) (Fin nO) (Fin nU) H)
  (pol : Fin nP ≃ Policy (Fin nU) H) {nΩ : ℕ} (K : Fin nS → Fin nΩ → ℝ)
  (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Fin nΩ → ℝ) (ob : Fin nO) (t : Fin (H + 1))
  (β : PolicyTemperature) (act : Option (Fin nU))

/-! ### Posterior and temperature -/

theorem soft_expectedFreeEnergy_top_of_none (π : Policy (Fin nU) H)
    (hb : x.softBeliefUnder K hK ξ π t.val = none) : x.gFrom (x.softBeliefUnder K hK ξ) π t.val = ⊤ := by
  unfold Trial.gFrom
  rw [hb]

section Positive

variable (hC : ∀ τ, τ ≤ H → ∀ o', 0 < x.gen.C.mass τ o')
include hC pol ob

theorem soft_expectedFreeEnergy_coe_of_some (π : Policy (Fin nU) H) {b : Belief (Fin nS)}
    (hb : x.softBeliefUnder K hK ξ π t.val = some b) :
    ∃ g : ℝ, x.gFrom (x.softBeliefUnder K hK ξ) π t.val = (g : EReal) := by
  have hb' : x.softBeliefUnder K hK ξ (pol (pol.symm π)) t.val = some b := by
    rw [Equiv.apply_symm_apply]; exact hb
  have h := x.soft_expectedFreeEnergy_eq_record pol K hK ξ ob t ⟨1, one_pos⟩ none hC (pol.symm π) b hb'
  rw [Equiv.apply_symm_apply] at h
  exact ⟨_, h⟩

theorem soft_expectedFreeEnergy_ne_bot (π : Policy (Fin nU) H) :
    x.gFrom (x.softBeliefUnder K hK ξ) π t.val ≠ ⊥ := by
  cases hb : x.softBeliefUnder K hK ξ π t.val with
  | none => rw [x.soft_expectedFreeEnergy_top_of_none K hK ξ t π hb]; simp
  | some b =>
    obtain ⟨g, hg⟩ := x.soft_expectedFreeEnergy_coe_of_some pol K hK ξ ob t hC π hb
    rw [hg]; exact EReal.coe_ne_bot _

theorem soft_expectedFreeEnergy_ne_top_iff (π : Policy (Fin nU) H) :
    x.gFrom (x.softBeliefUnder K hK ξ) π t.val ≠ ⊤ ↔ (x.softBeliefUnder K hK ξ π t.val).isSome := by
  cases hb : x.softBeliefUnder K hK ξ π t.val with
  | none => simp [x.soft_expectedFreeEnergy_top_of_none K hK ξ t π hb]
  | some b =>
    obtain ⟨g, hg⟩ := x.soft_expectedFreeEnergy_coe_of_some pol K hK ξ ob t hC π hb
    simp [hg]

/-- A policy has nonzero weight in the posterior exactly when its habit is
positive and it has a belief. -/
theorem soft_weight_ne_zero_iff (π : Policy (Fin nU) H) :
    PrecisionExists.weightOf (x.gen.E.weight π) (x.softFreeEnergy K hK ξ π t.val)
        (x.gFrom (x.softBeliefUnder K hK ξ) π t.val) ≠ 0 ↔
      0 < x.gen.E.weight π ∧ (x.softBeliefUnder K hK ξ π t.val).isSome := by
  rw [PrecisionExists.weightOf_ne_zero_iff, x.soft_expectedFreeEnergy_ne_top_iff pol K hK ξ ob t hC π]
  constructor
  · rintro ⟨he, hf, hg⟩
    exact ⟨lt_of_le_of_ne (x.gen.E.nonneg π) (Ne.symm he), hg⟩
  · rintro ⟨he, hb⟩
    refine ⟨he.ne', ?_, hb⟩
    rw [Ne, x.softFreeEnergy_eq_top_iff]
    exact Option.ne_none_iff_isSome.mpr hb

/-- The same for the prior over policies. -/
theorem soft_priorWeight_ne_zero_iff (π : Policy (Fin nU) H) :
    PrecisionExists.weightOf (x.gen.E.weight π) 0 (x.gFrom (x.softBeliefUnder K hK ξ) π t.val) ≠ 0 ↔
      0 < x.gen.E.weight π ∧ (x.softBeliefUnder K hK ξ π t.val).isSome := by
  rw [PrecisionExists.weightOf_ne_zero_iff, x.soft_expectedFreeEnergy_ne_top_iff pol K hK ξ ob t hC π]
  constructor
  · rintro ⟨he, -, hg⟩
    exact ⟨lt_of_le_of_ne (x.gen.E.nonneg π) (Ne.symm he), hg⟩
  · rintro ⟨he, hb⟩
    exact ⟨he.ne', by simp, hb⟩

end Positive

theorem softStepRecord_posterior (handed : Option (Fin nO → ℝ))
    (hC : ∀ τ, τ ≤ H → ∀ o', 0 < x.gen.C.mass τ o')
    (hlive : ∃ p, 0 < x.gen.E.weight (pol p) ∧ (x.softBeliefUnder K hK ξ (pol p) t.val).isSome)
    (hsettled : x.SettledFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val) :
    (x.softStepRecord pol K hK ξ ob t β act handed).PosteriorValid 0 := by
  have hFb : ∀ π, x.softFreeEnergy K hK ξ π t.val ≠ ⊥ := fun π => x.softFreeEnergy_ne_bot K hK ξ π t.val
  have hGb := fun π => x.soft_expectedFreeEnergy_ne_bot pol K hK ξ ob t hC π
  have h0b : ∀ π : Policy (Fin nU) H, (fun _ : Policy (Fin nU) H => (0 : EReal)) π ≠ ⊥ :=
    fun _ => by simp
  obtain ⟨p₀, he₀, hb₀⟩ := hlive
  have hw := fun π => x.soft_weight_ne_zero_iff pol K hK ξ ob t hC π
  have hv := fun π => x.soft_priorWeight_ne_zero_iff pol K hK ξ ob t hC π
  have hpost_pos : ∀ p, 0 < x.gen.E.weight (pol p) → (x.softBeliefUnder K hK ξ (pol p) t.val).isSome →
      0 < (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal := fun p he hb =>
    PrecisionExists.toReal_posterior_pos β x.gen.E _ _ hFb hGb (pol p) ((hw _).mpr ⟨he, hb⟩)
  have hprior_pos : ∀ p, 0 < x.gen.E.weight (pol p) → (x.softBeliefUnder K hK ξ (pol p) t.val).isSome →
      0 < (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal := fun p he hb =>
    PrecisionExists.toReal_posterior_pos β x.gen.E _ _ h0b hGb (pol p) ((hv _).mpr ⟨he, hb⟩)
  have hpost_log : ∀ p, 0 < x.gen.E.weight (pol p) → (x.softBeliefUnder K hK ξ (pol p) t.val).isSome →
      Real.log (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal = _ := fun p he hb =>
    PrecisionExists.log_toReal_posterior β x.gen.E _ _ hFb hGb (pol p) ((hw _).mpr ⟨he, hb⟩)
  have hprior_log : ∀ p, 0 < x.gen.E.weight (pol p) → (x.softBeliefUnder K hK ξ (pol p) t.val).isSome →
      Real.log (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal = _ := fun p he hb =>
    PrecisionExists.log_toReal_posterior β x.gen.E _ _ h0b hGb (pol p) ((hv _).mpr ⟨he, hb⟩)
  have hsum : ∑ π, (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val π).toReal = 1 :=
    PrecisionExists.sum_toReal_posterior β x.gen.E _ _ hFb hGb ⟨pol p₀, (hw _).mpr ⟨he₀, hb₀⟩⟩
  have hsum0 : ∑ π, (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val π).toReal = 1 :=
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
  · show |∑ p, (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal - 1| ≤ 0
    rw [Equiv.sum_comp pol fun π => (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val π).toReal, hsum]; simp
  · show |∑ p, (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal - 1| ≤ 0
    rw [Equiv.sum_comp pol fun π => (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val π).toReal, hsum0]; simp
  · intro p
    unfold StepRecord.Live
    show ((x.softBeliefUnder K hK ξ (pol p) t.val).bind fun _ =>
        if 0 < x.gen.E.weight (pol p) then
          some (Real.log (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal) else none).isSome ↔
      ((x.softBeliefUnder K hK ξ (pol p) t.val).map fun _ =>
        (x.softFreeEnergy K hK ξ (pol p) t.val).toReal).isSome ∧ 0 < x.gen.E.weight (pol p)
    cases x.softBeliefUnder K hK ξ (pol p) t.val <;>
      by_cases he : 0 < x.gen.E.weight (pol p) <;> simp [he]
  · intro p
    unfold StepRecord.Live
    show ((x.softBeliefUnder K hK ξ (pol p) t.val).bind fun _ =>
        if 0 < x.gen.E.weight (pol p) then
          some (Real.log (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal) else none).isSome ↔
      ((x.softBeliefUnder K hK ξ (pol p) t.val).map fun _ =>
        (x.softFreeEnergy K hK ξ (pol p) t.val).toReal).isSome ∧ 0 < x.gen.E.weight (pol p)
    cases x.softBeliefUnder K hK ξ (pol p) t.val <;>
      by_cases he : 0 < x.gen.E.weight (pol p) <;> simp [he]
  · intro p h
    show (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal = 0
    have hzero : PrecisionExists.weightOf (x.gen.E.weight (pol p))
        (x.softFreeEnergy K hK ξ (pol p) t.val) (x.gFrom (x.softBeliefUnder K hK ξ) (pol p) t.val) = 0 := by
      by_contra hne
      obtain ⟨he, hb⟩ := (hw _).mp hne
      rcases bind_ite_eq_none _ _ _ h with h1 | h1
      · rw [h1] at hb; exact absurd hb (by simp)
      · exact h1 he
    exact PrecisionExists.toReal_posterior_of_weight_zero β x.gen.E _ _ hFb hGb (pol p) hzero
  · intro p h
    show (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal = 0
    have hzero : PrecisionExists.weightOf (x.gen.E.weight (pol p)) 0
        (x.gFrom (x.softBeliefUnder K hK ξ) (pol p) t.val) = 0 := by
      by_contra hne
      obtain ⟨he, hb⟩ := (hv _).mp hne
      rcases bind_ite_eq_none _ _ _ h with h1 | h1
      · rw [h1] at hb; exact absurd hb (by simp)
      · exact h1 he
    exact PrecisionExists.toReal_posterior_of_weight_zero β x.gen.E _ _ h0b hGb (pol p) hzero
  · intro p l h
    obtain ⟨hb, he, rfl⟩ := bind_ite_eq_some _ _ _ _ h
    show Real.exp (Real.log (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal - 0) ≤
        (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal ∧
      (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal ≤
        Real.exp (Real.log (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal + 0)
    rw [sub_zero, add_zero, Real.exp_log (hpost_pos p he hb)]
    exact ⟨le_rfl, le_rfl⟩
  · intro p l h
    obtain ⟨hb, he, rfl⟩ := bind_ite_eq_some _ _ _ _ h
    show Real.exp (Real.log (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal - 0) ≤
        (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal ∧
      (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal ≤
        Real.exp (Real.log (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal + 0)
    rw [sub_zero, add_zero, Real.exp_log (hprior_pos p he hb)]
    exact ⟨le_rfl, le_rfl⟩
  · intro p q lp lq fp fq h1 h2 h3 h4
    obtain ⟨hbp, hep, rfl⟩ := bind_ite_eq_some _ _ _ _ h1
    obtain ⟨hbq, heq, rfl⟩ := bind_ite_eq_some _ _ _ _ h2
    have h3' : (x.softBeliefUnder K hK ξ (pol p) t.val).map (fun _ =>
        (x.softFreeEnergy K hK ξ (pol p) t.val).toReal) = some fp := h3
    have h4' : (x.softBeliefUnder K hK ξ (pol q) t.val).map (fun _ =>
        (x.softFreeEnergy K hK ξ (pol q) t.val).toReal) = some fq := h4
    obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.mp h3'
    obtain ⟨-, -, rfl⟩ := Option.map_eq_some_iff.mp h4'
    show |Real.log (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal -
        Real.log (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol q)).toReal -
        ((Real.log (x.gen.E.weight (pol p)) - (x.softFreeEnergy K hK ξ (pol p) t.val).toReal -
            (x.gFrom (x.softBeliefUnder K hK ξ) (pol p) t.val).toReal / β.beta) -
          (Real.log (x.gen.E.weight (pol q)) - (x.softFreeEnergy K hK ξ (pol q) t.val).toReal -
            (x.gFrom (x.softBeliefUnder K hK ξ) (pol q) t.val).toReal / β.beta))| ≤ 0
    rw [hpost_log p hep hbp, hpost_log q heq hbq]
    simp
  · intro p q lp lq h1 h2
    obtain ⟨hbp, hep, rfl⟩ := bind_ite_eq_some _ _ _ _ h1
    obtain ⟨hbq, heq, rfl⟩ := bind_ite_eq_some _ _ _ _ h2
    show |Real.log (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal -
        Real.log (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol q)).toReal -
        ((Real.log (x.gen.E.weight (pol p)) - 0 -
            (x.gFrom (x.softBeliefUnder K hK ξ) (pol p) t.val).toReal / β.beta) -
          (Real.log (x.gen.E.weight (pol q)) - 0 -
            (x.gFrom (x.softBeliefUnder K hK ξ) (pol q) t.val).toReal / β.beta))| ≤ 0
    rw [hprior_log p hep hbp, hprior_log q heq hbq]
    simp
  · have h := hsettled
    unfold Trial.SettledFrom Trial.precisionErrorFrom at h
    show |x.betaPrior.beta - β.beta + ∑ p, ((x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal -
        (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val (pol p)).toReal) *
          (x.gFrom (x.softBeliefUnder K hK ξ) (pol p) t.val).toReal| ≤ 0
    rw [Equiv.sum_comp pol fun π => ((x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val π).toReal -
        (x.priorFrom (x.softBeliefUnder K hK ξ) β t.val π).toReal) * (x.gFrom (x.softBeliefUnder K hK ξ) π t.val).toReal, h]
    simp

/-! ### Action -/

theorem beliefMass_softStepRecord (handed : Option (Fin nO → ℝ)) (p : Fin nP) (s : Fin nS) :
    (x.softStepRecord pol K hK ξ ob t β act handed).beliefMass p s =
      match x.softBeliefUnder K hK ξ (pol p) t.val with
      | some b => b.p s
      | none => 0 := by
  unfold StepRecord.beliefMass
  show (match (x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p) with
    | some b => b s
    | none => 0) = _
  cases x.softBeliefUnder K hK ξ (pol p) t.val <;> rfl

/-- The record's action mass is `Turn`'s, as a real number. -/
theorem actionMass_softStepRecord (handed : Option (Fin nO → ℝ)) (ht : t.val < H)
    (u : Fin nU) :
    (x.softStepRecord pol K hK ξ ob t β act handed).actionMass ht u =
      (x.actionMassFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val ht u).toReal := by
  unfold StepRecord.actionMass Trial.actionMassFrom
  rw [ENNReal.toReal_sum (fun π _ => by
    split_ifs
    · exact PrecisionExists.extendedPolicyPosterior_ne_top _ _ _ _ _
    · exact ENNReal.zero_ne_top)]
  rw [← Equiv.sum_comp pol]
  refine Finset.sum_congr rfl fun p _ => ?_
  show (if pol p ⟨t.val, ht⟩ = u then (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal else 0) = _
  split_ifs <;> simp

theorem softStepRecord_action (handed : Option (Fin nO → ℝ)) (ht : t.val < H) (a : Fin nU)
    (hsel : x.SelectsFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val ht a) :
    (x.softStepRecord pol K hK ξ ob t β (some a) handed).ActionValid 0 where
  estimate := fun s => by
    simp only [beliefMass_softStepRecord]
    show |(∑ p, (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal *
        (match x.softBeliefUnder K hK ξ (pol p) t.val with
         | some b => b.p s
         | none => 0)) -
      ∑ p, (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val (pol p)).toReal *
        (match x.softBeliefUnder K hK ξ (pol p) t.val with
         | some b => b.p s
         | none => 0)| ≤ 0
    simp
  action_iff := by
    show (some a).isSome ↔ t.val < H
    simp [ht]
  most := fun h a' ha u => by
    obtain rfl : a = a' := Option.some.inj ha
    rw [x.actionMass_softStepRecord pol K hK ξ ob t β (some a) handed h u,
      x.actionMass_softStepRecord pol K hK ξ ob t β (some a) handed h a, add_zero]
    refine ENNReal.toReal_mono ?_ (hsel u)
    unfold Trial.actionMassFrom
    refine ENNReal.sum_ne_top.mpr fun π _ => ?_
    split_ifs
    · exact PrecisionExists.extendedPolicyPosterior_ne_top _ _ _ _ _
    · exact ENNReal.zero_ne_top

/-! ### What is handed down -/

/-- **What `Turn` predicts for the next step is what the record checks**:
`Trial.predictedOutcomeAt` on the outcomes observed, at the turn's
temperature, is the likelihood applied to the record's predicted next
state. -/
theorem soft_predictedOutcomeAt_eq_record (handed : Option (Fin nO → ℝ)) (ht : t.val < H)
    (out : Fin H → TurnOutput (Fin nU)) (hβ : (out ⟨t.val, ht⟩).temperature = β)
    (o' : Fin nO) :
    x.predictedOutcomeAt K hK ξ out (t.val + 1) o' =
      ∑ s', (x.softStepRecord pol K hK ξ ob t β act handed).A s' o' *
        (x.softStepRecord pol K hK ξ ob t β act handed).predictedNext ht s' := by
  unfold Trial.predictedOutcomeAt
  refine Finset.sum_congr rfl fun s' _ => ?_
  congr 1
  show (∑ π : Policy (Fin nU) H,
      (if h : t.val < H then
        (x.posteriorFrom (x.softBeliefUnder K hK ξ)
          (x.softFreeEnergy K hK ξ)
          (out ⟨t.val, h⟩).temperature t.val π).toReal
       else 0) *
      ∑ s'', x.gen.model.B (x.actionAt π t.val) s'' s' *
        x.softMass K hK ξ π t.val s'') = _
  simp only [dif_pos ht, hβ, Trial.softMass]
  unfold StepRecord.predictedNext
  rw [← Equiv.sum_comp pol]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [beliefMass_softStepRecord]
  congr 1
  refine Finset.sum_congr rfl fun s'' _ => ?_
  have hact : x.actionAt (pol p) t.val = pol p ⟨t.val, ht⟩ := policySeq_lt _ _ _ ht
  rw [hact]
  cases x.softBeliefUnder K hK ξ (pol p) t.val <;> rfl

theorem softStepRecord_handedDown (ht : t.val < H) (out : Fin H → TurnOutput (Fin nU))
    (hβ : (out ⟨t.val, ht⟩).temperature = β) :
    (x.softStepRecord pol K hK ξ ob t β act (some fun o' =>
      x.predictedOutcomeAt K hK ξ out
        (t.val + 1) o')).HandedDownValid 0 where
  handed_iff := by
    show (some _).isSome ↔ t.val < H
    simp [ht]
  handed_eq := fun h d hd o' => by
    have hd' : (some fun o' =>
      x.predictedOutcomeAt K hK ξ out
        (t.val + 1) o') = some d := hd
    obtain rfl := Option.some.inj hd'
    beta_reduce
    rw [x.soft_predictedOutcomeAt_eq_record pol K hK ξ ob t β act (some fun o' =>
      x.predictedOutcomeAt K hK ξ out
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


/-! ### The record of a soft turn is valid -/

/-- **The record of soft turn `t`**, from a run's results: the temperature
and action of the turn, and what `Turn` predicts for the next step. -/
noncomputable def softTurnRecord (ht : t.val < H) (out : Fin H → TurnOutput (Fin nU)) :
    StepRecord nP nS nO nU H :=
  x.softStepRecord pol K hK ξ ob t (out ⟨t.val, ht⟩).temperature
    (some (out ⟨t.val, ht⟩).action)
    (some fun o' => x.predictedOutcomeAt K hK ξ out (t.val + 1) o')

/-- **A turn that reads a soft vector gives a valid step record for that
vector**, exactly (tolerance 0), in a trial whose preferences are positive
distributions at its steps and in which some policy with positive habit
still has a belief. `ℓ` is the outcome vector learning will use; a step's
validity does not constrain it. -/
theorem softTurnRecord_validRcv (ht : t.val < H) (out : Fin H → TurnOutput (Fin nU))
    (hy : x.SoftYields K hK ξ t.val ht (out ⟨t.val, ht⟩))
    (hC : ∀ τ, τ ≤ H → (∀ o', 0 < x.gen.C.mass τ o') ∧ ∑ o', x.gen.C.mass τ o' = 1)
    (hlive : ∃ p, 0 < x.gen.E.weight (pol p) ∧ (x.softBeliefUnder K hK ξ (pol p) t.val).isSome)
    (ℓ : Fin nO → ℝ) :
    (x.softTurnRecord pol K hK ξ ob t ht out).ValidRcv (.soft nΩ K (ξ t.val) ℓ) 0 where
  model := x.softStepRecord_model pol K hK ξ ob t _ _ _
  preference := x.softStepRecord_preference pol K hK ξ ob t _ _ _ hC
  belief := x.softStepRecord_belief pol K hK ξ ob t _ _ _
  g := x.softStepRecord_g pol K hK ξ ob t _ _ _ fun τ hτ => (hC τ hτ).1
  posterior := x.softStepRecord_posterior pol K hK ξ ob t _ _ _ (fun τ hτ => (hC τ hτ).1)
    hlive hy.1
  action := x.softStepRecord_action pol K hK ξ ob t _ _ ht _ hy.2
  handedDown := x.softStepRecord_handedDown pol K hK ξ ob t _ _ ht out rfl
  obs_said := fun o h => by cases h

/-- **The step at which a soft run stops has a valid record**: at the
temperature precision settled at, with no action and nothing handed down. -/
theorem softStepRecord_validAtStop
    (hsettled : x.SettledFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val)
    (hC : ∀ τ, τ ≤ H → (∀ o', 0 < x.gen.C.mass τ o') ∧ ∑ o', x.gen.C.mass τ o' = 1)
    (hlive : ∃ p, 0 < x.gen.E.weight (pol p) ∧ (x.softBeliefUnder K hK ξ (pol p) t.val).isSome)
    (ℓ : Fin nO → ℝ) :
    (x.softStepRecord pol K hK ξ ob t β none none).ValidAtStop (.soft nΩ K (ξ t.val) ℓ) 0 where
  model := x.softStepRecord_model pol K hK ξ ob t _ _ _
  preference := x.softStepRecord_preference pol K hK ξ ob t _ _ _ hC
  belief := x.softStepRecord_belief pol K hK ξ ob t _ _ _
  g := x.softStepRecord_g pol K hK ξ ob t _ _ _ fun τ hτ => (hC τ hτ).1
  posterior := x.softStepRecord_posterior pol K hK ξ ob t _ _ _ (fun τ hτ => (hC τ hτ).1)
    hlive hsettled
  estimate := fun s => by
    simp only [beliefMass_softStepRecord]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  no_action := rfl
  nothing_handed := rfl
  obs_said := fun o h => by cases h

/-! ### A step that receives nothing -/

/-- The record with the logarithm of the evidence left absent. -/
def _root_.DarkTower.AIF.StepRecord.withoutLogEvidence (r : StepRecord nP nS nO nU H) :
    StepRecord nP nS nO nU H :=
  { r with logEvidence := fun _ => none }

theorem _root_.DarkTower.AIF.StepRecord.withoutLogEvidence_predState
    (r : StepRecord nP nS nO nU H) (p : Fin nP) (b : Fin nS → ℝ) : ∀ k s,
      r.withoutLogEvidence.predState p b k s = r.predState p b k s := by
  intro k
  induction k with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    unfold StepRecord.predState
    by_cases h : r.step.val + k < H
    · rw [dif_pos (show r.withoutLogEvidence.step.val + k < H from h), dif_pos h]
      exact Finset.sum_congr rfl fun s₀ _ => by rw [ih s₀]; rfl
    · rw [dif_neg (show ¬ r.withoutLogEvidence.step.val + k < H from h), dif_neg h]
      exact ih s

theorem _root_.DarkTower.AIF.StepRecord.withoutLogEvidence_riskOf
    (r : StepRecord nP nS nO nU H) (p : Fin nP) (b : Fin nS → ℝ) :
    r.withoutLogEvidence.riskOf p b = r.riskOf p b := by
  unfold StepRecord.riskOf StepRecord.predOutcome
  simp only [StepRecord.withoutLogEvidence_predState]
  rfl

theorem _root_.DarkTower.AIF.StepRecord.withoutLogEvidence_ambiguityOf
    (r : StepRecord nP nS nO nU H) (p : Fin nP) (b : Fin nS → ℝ) :
    r.withoutLogEvidence.ambiguityOf p b = r.ambiguityOf p b := by
  unfold StepRecord.ambiguityOf
  simp only [StepRecord.withoutLogEvidence_predState]
  rfl

theorem _root_.DarkTower.AIF.StepRecord.withoutLogEvidence_noveltyOf
    (r : StepRecord nP nS nO nU H) (p : Fin nP) (b : Fin nS → ℝ) :
    r.withoutLogEvidence.noveltyOf p b = r.noveltyOf p b := by
  unfold StepRecord.noveltyOf
  simp only [StepRecord.withoutLogEvidence_predState]
  rfl

/-- The clauses that do not read the logarithm of the evidence hold of the
record without it. -/
theorem _root_.DarkTower.AIF.StepRecord.withoutLogEvidence_parts
    {r : StepRecord nP nS nO nU H} {ε : ℝ} (hm : r.ModelValid ε) (hp : r.PreferenceValid ε)
    (hg : r.GValid ε) (hpo : r.PosteriorValid ε) :
    r.withoutLogEvidence.ModelValid ε ∧ r.withoutLogEvidence.PreferenceValid ε ∧
      r.withoutLogEvidence.GValid ε ∧ r.withoutLogEvidence.PosteriorValid ε :=
  ⟨hm, hp,
    ⟨fun p b hb => by rw [StepRecord.withoutLogEvidence_riskOf]; exact hg.risk_eq p b hb,
      fun p b hb => by rw [StepRecord.withoutLogEvidence_ambiguityOf]; exact hg.ambiguity_eq p b hb,
      fun p b hb => by rw [StepRecord.withoutLogEvidence_noveltyOf]; exact hg.novelty_eq p b hb,
      hg.sum_eq, hg.novelty_zero, hg.ambiguity_zero⟩,
    ⟨hpo.beta0_pos, hpo.beta_pos, hpo.habit_nonneg, hpo.posterior_dist, hpo.prior_dist,
      hpo.logPosterior_iff, hpo.logPrior_iff, hpo.posterior_none, hpo.prior_none,
      hpo.posterior_exp, hpo.prior_exp, hpo.posterior_odds, hpo.prior_odds, hpo.precision⟩⟩

/-- On the zero vector the soft likelihood is 1 in every state. -/
theorem softLikelihood_zero_vec (hξ : ξ t.val = fun _ => 0) (s : Fin nS) :
    softLikelihood K (ξ t.val) s = 1 := by
  rw [hξ]
  simp [softLikelihood]

/-- So every recorded prior gives it evidence 1. -/
theorem softRecEvidence_zero_vec (hξ : ξ t.val = fun _ => 0) (p : Fin nP) {pr : Fin nS → ℝ}
    (hpr : x.softRecPrior pol K hK ξ t p = some pr) : softRecEvidence K ξ t pr = 1 := by
  unfold softRecEvidence
  simp only [softLikelihood_zero_vec K ξ t hξ, one_mul]
  exact (x.softRecPrior_dist pol K hK ξ t p hpr).2

/-- **Where nothing is received the belief is the prior and `F` is `F`
before**: the belief clauses of a step that received nothing, for the soft
record on the zero vector with the logarithm of the evidence left absent. -/
theorem softStepRecord_beliefNothing (hξ : ξ t.val = fun _ => 0)
    (handed : Option (Fin nO → ℝ)) :
    (x.softStepRecord pol K hK ξ ob t β act handed).withoutLogEvidence.BeliefValidNothing 0 := by
  have hbw := x.softStepRecord_belief pol K hK ξ ob t β act handed
  have hbel : ∀ p, (x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p) =
      x.softRecPrior pol K hK ξ t p := by
    intro p
    rw [x.soft_belief_of_prior pol K hK ξ t p]
    cases hpr : x.softRecPrior pol K hK ξ t p with
    | none => rfl
    | some pr =>
      have hev := x.softRecEvidence_zero_vec pol K hK ξ t hξ p hpr
      show (if softRecEvidence K ξ t pr = 0 then none
        else some fun z => softLikelihood K (ξ t.val) z * pr z / softRecEvidence K ξ t pr) =
          some pr
      rw [if_neg (by rw [hev]; exact one_ne_zero), hev]
      congr 1
      funext z
      rw [softLikelihood_zero_vec K ξ t hξ z, one_mul, div_one]
  refine ⟨hbw.first, hbw.prior_iff, hbw.prior_dist, hbel, fun _ => rfl, fun p => ?_⟩
  show (x.softBeliefUnder K hK ξ (pol p) t.val).map (fun _ =>
      (x.softFreeEnergy K hK ξ (pol p) t.val).toReal) = x.softRecFBefore pol K hK ξ t p
  cases hb : x.softBeliefUnder K hK ξ (pol p) t.val with
  | none =>
    have hpr : x.softRecPrior pol K hK ξ t p = none := by rw [← hbel p, hb]; rfl
    have hiff := x.softRecPrior_isSome_iff pol K hK ξ t p
    rw [hpr] at hiff
    cases hfb : x.softRecFBefore pol K hK ξ t p with
    | none => rfl
    | some fb => rw [hfb] at hiff; simp at hiff
  | some b =>
    obtain ⟨pr, h1, -, -⟩ := x.soft_belief_spec pol K hK ξ t p hb
    have hiff := x.softRecPrior_isSome_iff pol K hK ξ t p
    rw [h1] at hiff
    obtain ⟨fb, hfb⟩ := Option.isSome_iff_exists.mp (hiff.mp rfl)
    rw [hfb]
    show some (x.softFreeEnergy K hK ξ (pol p) t.val).toReal = some fb
    rw [x.soft_freeEnergy_toReal_step pol K hK ξ t p hb h1 hfb,
      x.softRecEvidence_zero_vec pol K hK ξ t hξ p h1, Real.log_one, sub_zero]

/-- **A turn that receives nothing gives a valid step record for nothing
received**: the soft turn on the zero vector, with the logarithm of the
evidence left absent. -/
theorem softTurnRecord_validNothing (hξ : ξ t.val = fun _ => 0) (ht : t.val < H)
    (out : Fin H → TurnOutput (Fin nU))
    (hy : x.SoftYields K hK ξ t.val ht (out ⟨t.val, ht⟩))
    (hC : ∀ τ, τ ≤ H → (∀ o', 0 < x.gen.C.mass τ o') ∧ ∑ o', x.gen.C.mass τ o' = 1)
    (hlive : ∃ p, 0 < x.gen.E.weight (pol p) ∧ (x.softBeliefUnder K hK ξ (pol p) t.val).isSome) :
    (x.softTurnRecord pol K hK ξ ob t ht out).withoutLogEvidence.ValidRcv .nothing 0 := by
  have h := x.softTurnRecord_validRcv pol K hK ξ ob t ht out hy hC hlive fun _ => 0
  obtain ⟨hm, hp, hg, hpo⟩ :=
    StepRecord.withoutLogEvidence_parts h.model h.preference h.g h.posterior
  exact
    { model := hm
      preference := hp
      belief := x.softStepRecord_beliefNothing pol K hK ξ ob t _ _ hξ _
      g := hg
      posterior := hpo
      action := ⟨h.action.estimate, h.action.action_iff, h.action.most⟩
      handedDown := ⟨h.handedDown.handed_iff, h.handedDown.handed_eq, h.handedDown.first_iff,
        h.handedDown.first_eq⟩
      obs_said := fun o ho => by cases ho }

/-- **The step at which a run stops having received nothing.** -/
theorem softStepRecord_validAtStop_nothing (hξ : ξ t.val = fun _ => 0)
    (hsettled : x.SettledFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t.val)
    (hC : ∀ τ, τ ≤ H → (∀ o', 0 < x.gen.C.mass τ o') ∧ ∑ o', x.gen.C.mass τ o' = 1)
    (hlive : ∃ p, 0 < x.gen.E.weight (pol p) ∧ (x.softBeliefUnder K hK ξ (pol p) t.val).isSome) :
    (x.softStepRecord pol K hK ξ ob t β none none).withoutLogEvidence.ValidAtStop .nothing 0 := by
  have h := x.softStepRecord_validAtStop pol K hK ξ ob t β hsettled hC hlive fun _ => 0
  obtain ⟨hm, hp, hg, hpo⟩ :=
    StepRecord.withoutLogEvidence_parts h.model h.preference h.g h.posterior
  exact
    { model := hm
      preference := hp
      belief := x.softStepRecord_beliefNothing pol K hK ξ ob t _ _ hξ _
      g := hg
      posterior := hpo
      estimate := h.estimate
      no_action := rfl
      nothing_handed := rfl
      obs_said := fun o ho => by cases ho }

end Trial

end DarkTower.AIF

#print axioms DarkTower.AIF.Trial.softTurnRecord_validRcv
#print axioms DarkTower.AIF.Trial.softTurnRecord_validNothing
