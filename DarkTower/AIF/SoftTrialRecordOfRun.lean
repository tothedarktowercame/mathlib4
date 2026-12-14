import DarkTower.AIF.TrialRecordOfRun
import DarkTower.AIF.SoftTurnRecord

/-!
# A soft run of a trial gives a valid record of the trial

Diagram queue DQ11 (`futon2 wm-defproject.clj`); the base case of the record
of several levels (design read by claude-11, whistles r45 Q3 and r48,
2026-12-14). `TrialRecordOfRun` proves that a stopped run with hard
observations gives a valid `TrialRecord`. A level above the lowest does not
observe outcomes: at each step it reads a vector `ξ t` through a kernel `K`
(`Trial.Stopped K hK ξ test`). This module builds the record of such a run
and proves it valid, exactly (tolerance 0).

The setting is a trial read from counts, started from its own first-state
counts or from a belief handed down (`Concentrations.trialOf`), read on any
kernel `K` with nonnegative entries and any stream `ξ`, that ends on a test
`f estimate ≤ χ` or at its planned length, and whose counts are then
forgotten once and learned (`Concentrations.learnForgetting`), the likelihood
and preference counts from outcome vectors `ℓ t` given with the run.

* `Trial.softBeliefUnder_eq_fwd`: a belief from soft perception is the
  normalised forward quantity of what was read, and where it exists the
  evidence is positive.
* `Trial.sum_softSmoothedMassUpTo_of_some`, `softSmoothedMassUpTo_self_of_some`:
  for a policy that still has a belief at the stop, its smoothed belief about
  each step run sums to 1, and about the stop step it is its belief there.
* `Trial.softStepRecord_chain_none`, `_chain_some`, `_chain_F`: the chain
  between two soft steps, as equalities.
* `Trial.stoppedRecord_runValid`: **the run part for a stopped run of any
  trial**, under the preference and live-policy hypotheses required by the
  generic step theorems. It does not read count tables.
* `Concentrations.SoftLive`: at every step run, some policy with positive
  habit still has a belief.
* `Concentrations.softLive_point`: every run with hard observations and a
  policy of positive habit meets it, so the hypothesis is not empty.
* `Concentrations.softRunRecord`: **the record of the soft run.** What was
  received at step `t` is `Rcv.soft K (ξ t) (ℓ t)`.
* `Concentrations.softRunRecord_valid`: **it is valid at tolerance 0**, given
  `SoftLive` and results for the planned turns that agree with the run on the
  turns taken.

## Where it differs from the hard run

* With hard observations and a likelihood read from counts no policy is ever
  ruled out. A kernel may have zero entries, so a soft vector can rule a
  policy out. The end-of-run estimate is still a distribution: a policy with
  no belief at the stop has posterior 0 there (`softPosterior_stop_of_none`),
  and every other policy's smoothed belief sums to 1.
* `SoftLive` is a hypothesis, not a consequence of the counts.

## Declared

* The kernel `K`, the stream `ξ` and the outcome vectors `ℓ` are any. That
  they are a link's kernel on the likelihood, what the level below passed up,
  and the link applied to it, is said by the record of a stack
  (`StackRecord`), not here.
* The hard run is the case `K = A`, `ξ = ℓ =` point masses, but its record
  stores `Rcv.said` rather than `Rcv.soft`. Its run theorem is therefore the
  separate hard form; the generic soft run theorem is used directly by
  `softRunRecord_runValid`.
* A run in which some steps read a vector and others receive nothing has the
  record of this module with the zero vector at those steps; the record that
  marks them `Rcv.nothing` is not built.
* The step record's `obs` field is not read for a soft step and is set to 0.
-/

namespace DarkTower.AIF

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

set_option linter.unusedSectionVars false

namespace Trial

section SoftForward

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (x : Trial S O U T) {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ)
  (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ)

/-- The forward quantity of what was read, under policy `π`. -/
noncomputable def softFwd (π : Policy U T) : ℕ → S → ℝ :=
  Smoothing.fwd (streamLikelihood K ξ) (fun τ => x.gen.model.B (x.actionAt π τ))
    x.gen.model.q₀ id

/-- The evidence of what was read up to step `t`, under policy `π`. -/
noncomputable def softEvidenceUpTo (π : Policy U T) (t : ℕ) : ℝ :=
  Smoothing.evidence (streamLikelihood K ξ) (fun τ => x.gen.model.B (x.actionAt π τ))
    x.gen.model.q₀ id t

include hK in
theorem softEvidenceUpTo_nonneg (π : Policy U T) (t : ℕ) : 0 ≤ x.softEvidenceUpTo K ξ π t :=
  Smoothing.evidence_nonneg _ _ _ _ (streamLikelihood_nonneg K hK ξ)
    (fun _ => x.gen.model.B_nonneg _) x.gen.model.q₀_nonneg t

/-- **A belief from soft perception is the normalised forward quantity of
what was read**, and where it exists the evidence is positive. -/
theorem softBeliefUnder_eq_fwd (π : Policy U T) : ∀ (t : ℕ) (b : Belief S),
    x.softBeliefUnder K hK ξ π t = some b →
      0 < x.softEvidenceUpTo K ξ π t ∧
        b.p = fun z => x.softFwd K ξ π t z / x.softEvidenceUpTo K ξ π t := by
  intro t
  induction t with
  | zero =>
    intro b hb
    have h : softUpdate K (ξ 0)
        (predictedState noTransition (initialBeliefAsBelief x.gen.model).p) = some b.p := by
      rw [← softBayes_p K hK noTransition noTransition_nonneg (ξ 0)]
      show (x.softBeliefUnder K hK ξ π 0).map (·.p) = _
      rw [hb]; rfl
    have hE : softEvidence K (ξ 0)
        (predictedState noTransition (initialBeliefAsBelief x.gen.model).p) =
        x.softEvidenceUpTo K ξ π 0 := by
      simp [softEvidence, predictedState_noTransition, softEvidenceUpTo, Smoothing.evidence,
        Smoothing.fwd, initialBeliefAsBelief, streamLikelihood]
    unfold softUpdate at h
    rw [hE] at h
    split_ifs at h with hz
    refine ⟨lt_of_le_of_ne (x.softEvidenceUpTo_nonneg K hK ξ π 0) (Ne.symm hz), ?_⟩
    rw [← Option.some.inj h]
    funext z
    simp [predictedState_noTransition, softFwd, Smoothing.fwd, initialBeliefAsBelief,
      streamLikelihood]
  | succ t ih =>
    intro b' hb'
    obtain ⟨b, hb⟩ := x.softBeliefUnder_some_of_succ K hK ξ π t hb'
    obtain ⟨hpos, hp⟩ := ih b hb
    have h : softUpdate K (ξ (t + 1))
        (predictedState (x.gen.model.B (x.actionAt π t)) b.p) = some b'.p := by
      rw [← softBayes_p K hK _ (x.gen.model.B_nonneg _) (ξ (t + 1)),
        ← x.softBeliefUnder_succ K hK ξ π t hb, hb']
      rfl
    have hstep : ∀ z, softLikelihood K (ξ (t + 1)) z *
        predictedState (x.gen.model.B (x.actionAt π t)) b.p z =
        x.softFwd K ξ π (t + 1) z / x.softEvidenceUpTo K ξ π t := fun z => by
      rw [hp]
      exact Smoothing.step_of_normalised (streamLikelihood K ξ)
        (fun τ => x.gen.model.B (x.actionAt π τ)) x.gen.model.q₀ id t
        (x.softEvidenceUpTo K ξ π t) z
    have hE : softEvidence K (ξ (t + 1))
        (predictedState (x.gen.model.B (x.actionAt π t)) b.p) =
        x.softEvidenceUpTo K ξ π (t + 1) / x.softEvidenceUpTo K ξ π t := by
      unfold softEvidence
      simp only [hstep]
      rw [← Finset.sum_div]
      rfl
    unfold softUpdate at h
    rw [hE] at h
    split_ifs at h with hz
    have hne : x.softEvidenceUpTo K ξ π (t + 1) ≠ 0 := fun h0 => hz (by rw [h0, zero_div])
    refine ⟨lt_of_le_of_ne (x.softEvidenceUpTo_nonneg K hK ξ π (t + 1)) (Ne.symm hne), ?_⟩
    rw [← Option.some.inj h]
    funext z
    rw [hstep]
    field_simp

variable [Fintype U]

/-- **The smoothed mass of a policy that still has a belief sums to 1.** -/
theorem sum_softSmoothedMassUpTo_of_some (n : ℕ) (π : Policy U T) (τ : ℕ) (hτ : τ ≤ n)
    {b : Belief S} (hb : x.softBeliefUnder K hK ξ π n = some b) :
    ∑ s, x.softSmoothedMassUpTo K ξ n π τ s = 1 := by
  have hpos := (x.softBeliefUnder_eq_fwd K hK ξ π n b hb).1
  have hn : τ + (n - τ) = n := by omega
  have hne : Smoothing.evidence (streamLikelihood K ξ)
      (fun τ' => x.gen.model.B (x.actionAt π τ')) x.gen.model.q₀ id (τ + (n - τ)) ≠ 0 := by
    rw [hn]; exact hpos.ne'
  unfold softSmoothedMassUpTo
  simp only [if_neg hne]
  exact Smoothing.smoothed_sum _ _ _ _ τ (n - τ) hne

/-- **With nothing read later, the smoothed mass is the belief.** -/
theorem softSmoothedMassUpTo_self_of_some (π : Policy U T) (n : ℕ) (s : S) {b : Belief S}
    (hb : x.softBeliefUnder K hK ξ π n = some b) :
    x.softSmoothedMassUpTo K ξ n π n s = b.p s := by
  obtain ⟨hpos, hp⟩ := x.softBeliefUnder_eq_fwd K hK ξ π n b hb
  have hne : Smoothing.evidence (streamLikelihood K ξ)
      (fun τ' => x.gen.model.B (x.actionAt π τ')) x.gen.model.q₀ id n ≠ 0 := hpos.ne'
  unfold softSmoothedMassUpTo
  simp only [Nat.sub_self, Nat.add_zero]
  rw [if_neg hne, Smoothing.smoothed_zero, hp]
  rfl

end SoftForward

end Trial

/-! ## The chain between two soft steps of `Turn` -/

namespace Trial

variable {nP nS nO nU H : ℕ} (x : Trial (Fin nS) (Fin nO) (Fin nU) H)
  (pol : Fin nP ≃ Policy (Fin nU) H) {nΩ : ℕ} (K : Fin nS → Fin nΩ → ℝ)
  (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Fin nΩ → ℝ) (ob : Fin nO) (t : Fin (H + 1))
  (ht : t.val < H) (β β' : PolicyTemperature) (act act' : Option (Fin nU))
  (handed handed' : Option (Fin nO → ℝ))

/-- A policy with no belief at a step has no prior at the next. -/
theorem softStepRecord_chain_none (p : Fin nP)
    (hb : (x.softStepRecord pol K hK ξ ob t β act handed).belief p = none) :
    (x.softStepRecord pol K hK ξ ob ⟨t.val + 1, by omega⟩ β' act' handed').priorUnder p =
      none := by
  have hb' : (x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p) = none := hb
  rw [Option.map_eq_none_iff] at hb'
  show (x.softBeliefUnder K hK ξ (pol p) t.val).map
    (fun b => predictedState (x.gen.model.B (x.actionAt (pol p) t.val)) b.p) = none
  rw [hb']; rfl

/-- The prior at the next step is the belief pushed through the policy's
action, as an equality. -/
theorem softStepRecord_chain_some (p : Fin nP) (b : Fin nS → ℝ)
    (hb : (x.softStepRecord pol K hK ξ ob t β act handed).belief p = some b) :
    ∃ pr, (x.softStepRecord pol K hK ξ ob ⟨t.val + 1, by omega⟩ β' act' handed').priorUnder p =
        some pr ∧
      ∀ s', pr s' = ∑ s, b s * x.gen.model.B (pol p ⟨t.val, ht⟩) s s' := by
  have hb' : (x.softBeliefUnder K hK ξ (pol p) t.val).map (·.p) = some b := hb
  obtain ⟨bb, hbb, rfl⟩ := Option.map_eq_some_iff.mp hb'
  refine ⟨predictedState (x.gen.model.B (x.actionAt (pol p) t.val)) bb.p, ?_, fun s' => ?_⟩
  · show (x.softBeliefUnder K hK ξ (pol p) t.val).map
      (fun b => predictedState (x.gen.model.B (x.actionAt (pol p) t.val)) b.p) = some _
    rw [hbb]; rfl
  · unfold predictedState actionAt
    rw [policySeq_lt x.horizon_pos (pol p) t.val ht]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- `F` before the next step is `F` at this one. -/
theorem softStepRecord_chain_F (p : Fin nP) :
    (x.softStepRecord pol K hK ξ ob ⟨t.val + 1, by omega⟩ β' act' handed').FBefore p =
      ((x.softStepRecord pol K hK ξ ob t β act handed).F p).value := rfl

end Trial

/-! ## The run part of a stopped run of any trial -/

namespace Trial

variable {nP nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (x : Trial (Fin nS) (Fin nO) (Fin nU) H)
  (pol : Fin nP ≃ Policy (Fin nU) H) {nΩ : ℕ} (K : Fin nS → Fin nΩ → ℝ)
  (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Fin nΩ → ℝ)
  {f : (Fin nS → ℝ) → ℝ} {χ : ℝ} (h : x.Stopped K hK ξ fun p => f p ≤ χ)
  (ℓ : ℕ → Fin nO → ℝ) (out : Fin H → TurnOutput (Fin nU))

/-- A positive-habit policy remains live at every stored step. -/
def RunLive : Prop := ∀ t, t ≤ h.stop → ∃ p, 0 < x.gen.E.weight (pol p) ∧
  (x.softBeliefUnder K hK ξ (pol p) t).isSome

noncomputable def stoppedEstimate (τ : ℕ) : Fin nS → ℝ :=
  x.softStateEstimateUpTo K hK ξ h.stopTemperature h.stop τ

noncomputable def stoppedStep (t : Fin (H + 1)) : StepRecord nP nS nO nU H :=
  if ht : t.val < h.stop then x.softTurnRecord pol K hK ξ 0 t (lt_of_lt_of_le ht h.stop_le) out
  else x.softStepRecord pol K hK ξ 0 t h.stopTemperature none none

/-- The record of a stopped run of any trial: the fields `RunValid` reads
come from the run; the counts, the learning and forgetting rates and the
handed belief are copied from `base`, since `RunValid` reads none of them
but the handed belief. -/
noncomputable def stoppedRecord (base : TrialRecord nP nS nO nU H) : TrialRecord nP nS nO nU H where
  stop := ⟨h.stop, Nat.lt_succ_of_le h.stop_le⟩
  step := fun t => if t.val ≤ h.stop then some (x.stoppedStep pol K hK ξ h out t) else none
  rcv := fun t => if t.val ≤ h.stop then some (.soft nΩ K (ξ t.val) (ℓ t.val)) else none
  smoothed := fun t => if t.val ≤ h.stop then some (x.stoppedEstimate K hK ξ h t.val) else none
  etaA := base.etaA; etaC := base.etaC; etaE := base.etaE
  omegaA := base.omegaA; omegaC := base.omegaC; omegaD := base.omegaD; omegaE := base.omegaE
  testValue := fun t => if t.val ≤ h.stop then
    some (f (x.softStateEstimateUpTo K hK ξ (h.temperatureAt t.val) t.val 0)) else none
  testBound := χ
  aBefore := base.aBefore; aAfter := base.aAfter
  cBefore := base.cBefore; cAfter := base.cAfter
  dBefore := base.dBefore; dAfter := base.dAfter
  eBefore := base.eBefore; eAfter := base.eAfter
  dHanded := base.dHanded

set_option maxHeartbeats 2000000 in
/-- **The record of a stopped run of any trial satisfies the run clauses.**
The assumptions are exactly those used by the generic soft step theorems:
positive canonical preferences, agreement with the stopped run, and a live
positive-habit policy at every stored step. -/
theorem stoppedRecord_runValid (hC : ∀ τ ≤ H,
    (∀ o, 0 < x.gen.C.mass τ o) ∧ ∑ o, x.gen.C.mass τ o = 1)
    (hout : h.Agrees out) (hlive : x.RunLive pol K hK ξ h)
    (base : TrialRecord nP nS nO nU H)
    (hhanded : ∀ d, base.dHanded = some d → IsDist 0 d ∧ x.gen.model.q₀ = d) :
    (x.stoppedRecord pol K hK ξ h ℓ out base).RunValid 0 := by
  let R := x.stoppedRecord pol K hK ξ h ℓ out base
  have hstep (t : Fin (H + 1)) (ht : t.val < h.stop) :
      (x.stoppedStep pol K hK ξ h out t).ValidRcv (.soft nΩ K (ξ t.val) (ℓ t.val)) 0 := by
    unfold stoppedStep
    rw [dif_pos ht]
    apply x.softTurnRecord_validRcv pol K hK ξ 0 t _ out
    · rw [hout t.val ht]; exact h.yields t.val ht
    · exact hC
    · exact hlive t.val ht.le
  have hstop : (x.stoppedStep pol K hK ξ h out ⟨h.stop, Nat.lt_succ_of_le h.stop_le⟩).ValidAtStop
      (.soft nΩ K (ξ h.stop) (ℓ h.stop)) 0 := by
    unfold stoppedStep
    rw [dif_neg (lt_irrefl _)]
    apply x.softStepRecord_validAtStop pol K hK ξ 0
      ⟨h.stop, Nat.lt_succ_of_le h.stop_le⟩ h.stopTemperature
    · exact h.settled
    · exact hC
    · exact hlive h.stop le_rfl
  have hpost : ∑ p, x.softPosteriorAt K hK ξ h.stopTemperature h.stop (pol p) = 1 := by
    have hp := hstop.posterior.posterior_dist.2
    unfold stoppedStep at hp
    rw [dif_neg (lt_irrefl _)] at hp
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hp (abs_nonneg _)))
  have hnone (p : Fin nP) (hb : x.softBeliefUnder K hK ξ (pol p) h.stop = none) :
      x.softPosteriorAt K hK ξ h.stopTemperature h.stop (pol p) = 0 := by
    have hp := hstop.posterior.posterior_none p
    unfold stoppedStep at hp
    rw [dif_neg (lt_irrefl _)] at hp
    refine hp ?_
    show (x.softBeliefUnder K hK ξ (pol p) h.stop).bind _ = none
    rw [hb]; rfl
  have hsum (τ : ℕ) (hτ : τ ≤ h.stop) : ∑ s, x.stoppedEstimate K hK ξ h τ s = 1 := by
    unfold stoppedEstimate Trial.softStateEstimateUpTo
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← Equiv.sum_comp pol]
    refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) hpost
    cases hb : x.softBeliefUnder K hK ξ (pol p) h.stop with
    | none => rw [hnone p hb, zero_mul]
    | some b => rw [x.sum_softSmoothedMassUpTo_of_some K hK ξ h.stop (pol p) τ hτ hb, mul_one]
  refine {
    step_iff := fun t => by simp only [R, stoppedRecord, Fin.le_def]; split_ifs with q <;> simp [q]
    rcv_iff := fun t => by simp only [R, stoppedRecord, Fin.le_def]; split_ifs with q <;> simp [q]
    smoothed_iff := fun t => by simp only [R, stoppedRecord, Fin.le_def]; split_ifs with q <;> simp [q]
    index := fun t r hr => by
      simp only [R, stoppedRecord] at hr; split_ifs at hr with q
      obtain rfl := Option.some.inj hr
      unfold stoppedStep; split_ifs <;> rfl
    same := fun t t' r r' hr hr' => by
      simp only [R, stoppedRecord] at hr hr'; split_ifs at hr with q; split_ifs at hr' with q'
      obtain rfl := Option.some.inj hr; obtain rfl := Option.some.inj hr'
      unfold stoppedStep; split_ifs <;> exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl,rfl,rfl⟩
    before := fun t r rc ht hr hrc => by
      simp only [R, stoppedRecord] at hr hrc; split_ifs at hr with q; split_ifs at hrc with q'
      obtain rfl := Option.some.inj hr; obtain rfl := Option.some.inj hrc
      exact hstep t (Fin.lt_def.mp ht)
    atStop := fun r rc hr hrc => by
      simp only [R, stoppedRecord] at hr hrc
      rw [if_pos le_rfl] at hr hrc
      obtain rfl := Option.some.inj hr; obtain rfl := Option.some.inj hrc
      exact hstop
    chain_none := fun t ht r r' hr hr' p hb => by
      simp only [R, stoppedRecord] at hr hr'; split_ifs at hr with q; split_ifs at hr' with q'
      obtain rfl := Option.some.inj hr; obtain rfl := Option.some.inj hr'
      obtain ⟨β₁,act₁,hand₁,e₁⟩ : ∃ β act hand, x.stoppedStep pol K hK ξ h out t =
          x.softStepRecord pol K hK ξ 0 t β act hand := by
        unfold stoppedStep; split_ifs <;> exact ⟨_,_,_,rfl⟩
      obtain ⟨β₂,act₂,hand₂,e₂⟩ : ∃ β act hand,
          x.stoppedStep pol K hK ξ h out ⟨t.val+1, by omega⟩ =
            x.softStepRecord pol K hK ξ 0 ⟨t.val+1, by omega⟩ β act hand := by
        unfold stoppedStep; split_ifs <;> exact ⟨_,_,_,rfl⟩
      rw [e₁] at hb; rw [e₂]
      exact x.softStepRecord_chain_none pol K hK ξ 0 t ht _ _ _ _ _ _ p hb
    chain_some := fun t ht r r' hr hr' p b hb => by
      simp only [R, stoppedRecord] at hr hr'; split_ifs at hr with q; split_ifs at hr' with q'
      obtain rfl := Option.some.inj hr; obtain rfl := Option.some.inj hr'
      obtain ⟨β₁,act₁,hand₁,e₁⟩ : ∃ β act hand, x.stoppedStep pol K hK ξ h out t =
          x.softStepRecord pol K hK ξ 0 t β act hand := by
        unfold stoppedStep; split_ifs <;> exact ⟨_,_,_,rfl⟩
      obtain ⟨β₂,act₂,hand₂,e₂⟩ : ∃ β act hand,
          x.stoppedStep pol K hK ξ h out ⟨t.val+1, by omega⟩ =
            x.softStepRecord pol K hK ξ 0 ⟨t.val+1, by omega⟩ β act hand := by
        unfold stoppedStep; split_ifs <;> exact ⟨_,_,_,rfl⟩
      rw [e₁] at hb
      obtain ⟨pr,hpr,hval⟩ := x.softStepRecord_chain_some pol K hK ξ 0 t ht
        β₁ β₂ act₁ act₂ hand₁ hand₂ p b hb
      refine ⟨pr,by rw [e₂]; exact hpr,fun s => ?_⟩
      have ee : pr s = ∑ q, b q * (x.stoppedStep pol K hK ξ h out t).B
          ((x.stoppedStep pol K hK ξ h out t).policy p ⟨t.val, ht⟩) q s := by
        rw [e₁]; exact hval s
      rw [ee]; simp
    chain_F := fun t ht r r' hr hr' p => by
      simp only [R, stoppedRecord] at hr hr'; split_ifs at hr with q; split_ifs at hr' with q'
      obtain rfl := Option.some.inj hr; obtain rfl := Option.some.inj hr'
      obtain ⟨β₁,act₁,hand₁,e₁⟩ : ∃ β act hand, x.stoppedStep pol K hK ξ h out t =
          x.softStepRecord pol K hK ξ 0 t β act hand := by
        unfold stoppedStep; split_ifs <;> exact ⟨_,_,_,rfl⟩
      obtain ⟨β₂,act₂,hand₂,e₂⟩ : ∃ β act hand,
          x.stoppedStep pol K hK ξ h out ⟨t.val+1, by omega⟩ =
            x.softStepRecord pol K hK ξ 0 ⟨t.val+1, by omega⟩ β act hand := by
        unfold stoppedStep; split_ifs <;> exact ⟨_,_,_,rfl⟩
      rw [e₁,e₂]
      exact x.softStepRecord_chain_F pol K hK ξ 0 t ht _ _ _ _ _ _ p
    handed_D := fun d hd => by
      obtain ⟨hdist, heq⟩ := hhanded d hd
      refine ⟨hdist, fun t r hr => ?_⟩
      simp only [R, stoppedRecord] at hr; split_ifs at hr with q
      obtain rfl := Option.some.inj hr
      unfold stoppedStep; split_ifs <;> exact heq
    smoothed_dist := fun t y hy => by
      simp only [R, stoppedRecord] at hy; split_ifs at hy with q
      obtain rfl := Option.some.inj hy
      refine ⟨fun s => x.softStateEstimateUpTo_nonneg K hK ξ _ _ _ s, ?_⟩
      rw [hsum t.val q]; simp
    smoothed_stop := fun r y hr hy s => by
      simp only [R, stoppedRecord] at hr hy; rw [if_pos le_rfl] at hr hy
      obtain rfl := Option.some.inj hr; obtain rfl := Option.some.inj hy
      unfold stoppedStep; rw [dif_neg (lt_irrefl _)]
      have ee : x.stoppedEstimate K hK ξ h h.stop s =
          (x.softStepRecord pol K hK ξ 0 ⟨h.stop, Nat.lt_succ_of_le h.stop_le⟩
            h.stopTemperature none none).stateEstimate s := by
        show _ = ∑ p, (x.posteriorFrom (x.softBeliefUnder K hK ξ)
          (x.softFreeEnergy K hK ξ) h.stopTemperature h.stop (pol p)).toReal *
          (match x.softBeliefUnder K hK ξ (pol p) h.stop with | some b => b.p s | none => 0)
        unfold stoppedEstimate Trial.softStateEstimateUpTo
        rw [← Equiv.sum_comp pol]
        refine Finset.sum_congr rfl fun p _ => ?_
        cases hb : x.softBeliefUnder K hK ξ (pol p) h.stop with
        | none => rw [hnone p hb, zero_mul]; simp
        | some b =>
          rw [x.softSmoothedMassUpTo_self_of_some K hK ξ (pol p) h.stop s hb]
          rfl
      rw [ee]; simp
    test_iff := fun t => by simp only [R, stoppedRecord, Fin.le_def]; split_ifs with q <;> simp [q]
    test_met := fun hlt v hv => by
      simp only [R, stoppedRecord] at hv; rw [if_pos le_rfl] at hv
      obtain rfl := Option.some.inj hv
      unfold Stopped.temperatureAt; rw [dif_neg (lt_irrefl _)]; exact h.met hlt
    test_not_before := fun t v ht hv => by
      have ht' : t.val < h.stop := Fin.lt_def.mp ht
      simp only [R, stoppedRecord] at hv; rw [if_pos ht'.le] at hv
      obtain rfl := Option.some.inj hv
      unfold Stopped.temperatureAt; rw [dif_pos ht']; exact not_le.mp (h.not_before t.val ht') }

end Trial

/-! ## The record of a soft run -/

namespace Concentrations

variable {nP nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (c : Concentrations (Fin nS) (Fin nO) (Fin nU) H) (β : PolicyTemperature) (hT : 0 < H)
  {hd : Option (HandedDown (Fin nS))}
  (pol : Fin nP ≃ Policy (Fin nU) H) {nΩ : ℕ} {K : Fin nS → Fin nΩ → ℝ}
  {hK : ∀ s ω, 0 ≤ K s ω} {ξ : ℕ → Fin nΩ → ℝ} {f : (Fin nS → ℝ) → ℝ} {χ : ℝ}
  (h : (c.trialOf β hT hd).Stopped K hK ξ fun p => f p ≤ χ)
  (ℓ : ℕ → Fin nO → ℝ) (hℓ : ∀ t o, 0 ≤ ℓ t o)
  (out : Fin H → TurnOutput (Fin nU)) (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)

/-- The habit of the trial is the counts' own, handed down or not. -/
theorem trialOf_E (π : Policy (Fin nU) H) :
    (c.trialOf β hT hd).gen.E.weight π = c.e.weight π := by
  cases hd <;> rfl

/-- **Some policy the habit allows still has a belief at every step run.**
With hard observations and a likelihood read from counts this always holds
(`trial_live`); a soft vector read through a kernel with zero entries can rule
every policy out, so it is a hypothesis here. -/
def SoftLive : Prop :=
  ∀ t, t ≤ h.stop → ∃ p, 0 < c.e.weight (pol p) ∧
    ((c.trialOf β hT hd).softBeliefUnder K hK ξ (pol p) t).isSome

/-- **The hypothesis is met by every run with hard observations** in which
some policy has positive habit: there no policy is ever ruled out. -/
theorem softLive_point (r : StoppedRun (c.trialOf β hT hd) fun p => f p ≤ χ)
    (hE : ∃ π, 0 < c.e.weight π) : c.SoftLive β hT pol r.halt := by
  intro t _
  obtain ⟨p, hp, hb⟩ := c.trial_live β hT pol hE r.obs t
  refine ⟨p, ?_, ?_⟩
  · rw [← c.trialOf_E β hT (hd := hd)]; exact hp
  · rw [Trial.softBeliefUnder_point]; exact hb

/-- The estimate of the state at step `τ` once the soft run has stopped. -/
noncomputable def softRunEstimate (τ : ℕ) : Fin nS → ℝ :=
  (c.trialOf β hT hd).softStateEstimateUpTo K hK ξ h.stopTemperature h.stop τ

/-- The record of step `t` of the soft run: `Trial.softTurnRecord` before the
stop; at the stop, the step at the stop's temperature with no action and
nothing handed down. The record's `obs` field is not read for a soft step and
is set to 0. -/
noncomputable def softRunStep (t : Fin (H + 1)) : StepRecord nP nS nO nU H :=
  if ht : t.val < h.stop then
    (c.trialOf β hT hd).softTurnRecord pol K hK ξ 0 t (lt_of_lt_of_le ht h.stop_le) out
  else (c.trialOf β hT hd).softStepRecord pol K hK ξ 0 t h.stopTemperature none none

/-- The counts after the soft run: forgotten once, then learned from the steps
run, the likelihood and preference counts from the outcome vectors `ℓ`. -/
noncomputable def softRunAfter : Concentrations (Fin nS) (Fin nO) (Fin nU) H :=
  c.learnForgetting ρ (c.trialOf β hT hd) η hη K hK ξ ℓ hℓ h.stopTemperature h.stop

/-- **The record of a soft run of a trial read from counts.** -/
noncomputable def softRunRecord : TrialRecord nP nS nO nU H where
  stop := ⟨h.stop, Nat.lt_succ_of_le h.stop_le⟩
  step := fun t => if t.val ≤ h.stop then some (c.softRunStep β hT pol h out t) else none
  rcv := fun t => if t.val ≤ h.stop then some (.soft nΩ K (ξ t.val) (ℓ t.val)) else none
  smoothed := fun t => if t.val ≤ h.stop then some (c.softRunEstimate β hT h t.val) else none
  etaA := η
  etaC := η
  etaE := η
  omegaA := ρ.a.val
  omegaC := ρ.c.val
  omegaD := ρ.d.val
  omegaE := ρ.e.val
  testValue := fun t =>
    if t.val ≤ h.stop then
      some (f ((c.trialOf β hT hd).softStateEstimateUpTo K hK ξ (h.temperatureAt t.val) t.val 0))
    else none
  testBound := χ
  aBefore := fun s o' => c.a.conc o' s
  aAfter := fun s o' => (c.softRunAfter β hT h ℓ hℓ ρ η hη).a.conc o' s
  cBefore := c.c
  cAfter := (c.softRunAfter β hT h ℓ hℓ ρ η hη).c
  dBefore := c.d
  dAfter := (c.softRunAfter β hT h ℓ hℓ ρ η hη).d
  eBefore := fun p => c.e.weight (pol p)
  eAfter := fun p => (c.softRunAfter β hT h ℓ hℓ ρ η hη).e.weight (pol p)
  dHanded := hd.map fun h' => h'.first.p

/-! ### The steps -/

theorem softLive_trial (hlive : c.SoftLive β hT pol h) (t : ℕ) (ht : t ≤ h.stop) :
    ∃ p, 0 < (c.trialOf β hT hd).gen.E.weight (pol p) ∧
      ((c.trialOf β hT hd).softBeliefUnder K hK ξ (pol p) t).isSome := by
  obtain ⟨p, hp, hb⟩ := hlive t ht
  exact ⟨p, by rw [trialOf_E]; exact hp, hb⟩

theorem softRunStep_eq (t : Fin (H + 1)) :
    ∃ β' act handed, c.softRunStep β hT pol h out t =
      (c.trialOf β hT hd).softStepRecord pol K hK ξ 0 t β' act handed := by
  unfold softRunStep
  split_ifs with ht
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

theorem eq_of_softRunRecord_step {t : Fin (H + 1)} {r' : StepRecord nP nS nO nU H}
    (hr : (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).step t = some r') :
    t.val ≤ h.stop ∧ r' = c.softRunStep β hT pol h out t := by
  have h' : (if t.val ≤ h.stop then some (c.softRunStep β hT pol h out t) else none) =
    some r' := hr
  split_ifs at h' with hle
  exact ⟨hle, (Option.some.inj h').symm⟩

theorem eq_of_softRunRecord_rcv {t : Fin (H + 1)} {rc : Rcv nS nO}
    (hr : (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).rcv t = some rc) :
    t.val ≤ h.stop ∧ rc = .soft nΩ K (ξ t.val) (ℓ t.val) := by
  have h' : (if t.val ≤ h.stop then some (Rcv.soft nΩ K (ξ t.val) (ℓ t.val) : Rcv nS nO)
    else none) = some rc := hr
  split_ifs at h' with hle
  exact ⟨hle, (Option.some.inj h').symm⟩

/-- **Each step before the stop is a valid step for the vector read.** -/
theorem softRunStep_validRcv (hout : h.Agrees out) (hlive : c.SoftLive β hT pol h)
    (t : Fin (H + 1)) (ht : t.val < h.stop) :
    (c.softRunStep β hT pol h out t).ValidRcv (.soft nΩ K (ξ t.val) (ℓ t.val)) 0 := by
  unfold softRunStep
  rw [dif_pos ht]
  have hy : (c.trialOf β hT hd).SoftYields K hK ξ t.val (lt_of_lt_of_le ht h.stop_le)
      (out ⟨t.val, lt_of_lt_of_le ht h.stop_le⟩) := by
    rw [hout t.val ht]
    exact h.yields t.val ht
  exact (c.trialOf β hT hd).softTurnRecord_validRcv pol K hK ξ 0 t _ out hy (c.trial_C β hT)
    (c.softLive_trial β hT pol h hlive t.val ht.le) (ℓ t.val)

/-- **The step at the stop is a valid stopping step.** -/
theorem softRunStep_validAtStop (hlive : c.SoftLive β hT pol h) :
    (c.softRunStep β hT pol h out ⟨h.stop, Nat.lt_succ_of_le h.stop_le⟩).ValidAtStop
      (.soft nΩ K (ξ h.stop) (ℓ h.stop)) 0 := by
  unfold softRunStep
  rw [dif_neg (lt_irrefl _)]
  exact (c.trialOf β hT hd).softStepRecord_validAtStop pol K hK ξ 0
    ⟨h.stop, Nat.lt_succ_of_le h.stop_le⟩ h.stopTemperature h.settled (c.trial_C β hT)
    (c.softLive_trial β hT pol h hlive h.stop le_rfl) (ℓ h.stop)

include ℓ out in
/-- The posterior over policies at the stop sums to 1. -/
theorem sum_softPosterior_stop (hlive : c.SoftLive β hT pol h) :
    ∑ p, (c.trialOf β hT hd).softPosteriorAt K hK ξ h.stopTemperature h.stop (pol p) = 1 := by
  have h1 := ((c.softRunStep_validAtStop β hT pol h ℓ out hlive).posterior.posterior_dist).2
  unfold softRunStep at h1
  rw [dif_neg (lt_irrefl _)] at h1
  have h' : |∑ p, (c.trialOf β hT hd).softPosteriorAt K hK ξ h.stopTemperature h.stop (pol p)
      - 1| ≤ 0 := h1
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h' (abs_nonneg _)))

include ℓ out in
/-- A policy with no belief at the stop has posterior 0 there. -/
theorem softPosterior_stop_of_none (hlive : c.SoftLive β hT pol h) (p : Fin nP)
    (hb : (c.trialOf β hT hd).softBeliefUnder K hK ξ (pol p) h.stop = none) :
    (c.trialOf β hT hd).softPosteriorAt K hK ξ h.stopTemperature h.stop (pol p) = 0 := by
  have h1 := (c.softRunStep_validAtStop β hT pol h ℓ out hlive).posterior.posterior_none p
  unfold softRunStep at h1
  rw [dif_neg (lt_irrefl _)] at h1
  refine h1 ?_
  show ((c.trialOf β hT hd).softBeliefUnder K hK ξ (pol p) h.stop).bind _ = none
  rw [hb]; rfl

include ℓ out in
/-- **The end-of-run estimate about each step run is a distribution**: a
policy that has lost its belief has posterior 0, and the smoothed belief of
every other policy sums to 1. -/
theorem softRunEstimate_sum (hlive : c.SoftLive β hT pol h) (τ : ℕ) (hτ : τ ≤ h.stop) :
    ∑ s, c.softRunEstimate β hT h τ s = 1 := by
  unfold softRunEstimate Trial.softStateEstimateUpTo
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [← Equiv.sum_comp pol]
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_)
    (c.sum_softPosterior_stop β hT pol h ℓ out hlive)
  cases hb : (c.trialOf β hT hd).softBeliefUnder K hK ξ (pol p) h.stop with
  | none => rw [c.softPosterior_stop_of_none β hT pol h ℓ out hlive p hb, zero_mul]
  | some b =>
    rw [(c.trialOf β hT hd).sum_softSmoothedMassUpTo_of_some K hK ξ h.stop (pol p) τ hτ hb,
      mul_one]

include ℓ out in
/-- **The end-of-run estimate about the stop step is the stop step's state
estimate.** -/
theorem softRunEstimate_stop (hlive : c.SoftLive β hT pol h) (s : Fin nS) :
    c.softRunEstimate β hT h h.stop s =
      (c.softRunStep β hT pol h out ⟨h.stop, Nat.lt_succ_of_le h.stop_le⟩).stateEstimate s := by
  unfold softRunStep
  rw [dif_neg (lt_irrefl _)]
  show _ = ∑ p, ((c.trialOf β hT hd).posteriorFrom ((c.trialOf β hT hd).softBeliefUnder K hK ξ)
      ((c.trialOf β hT hd).softFreeEnergy K hK ξ) h.stopTemperature h.stop (pol p)).toReal *
    (match (c.trialOf β hT hd).softBeliefUnder K hK ξ (pol p) h.stop with
     | some b => b.p s
     | none => 0)
  unfold softRunEstimate Trial.softStateEstimateUpTo
  rw [← Equiv.sum_comp pol]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases hb : (c.trialOf β hT hd).softBeliefUnder K hK ξ (pol p) h.stop with
  | none =>
    have h0 := c.softPosterior_stop_of_none β hT pol h ℓ out hlive p hb
    rw [h0, zero_mul]
    simp
  | some b =>
    rw [(c.trialOf β hT hd).softSmoothedMassUpTo_self_of_some K hK ξ (pol p) h.stop s hb]
    rfl

/-! ### Learning -/

theorem softRunRecord_vecAt (t : Fin (H + 1)) (o' : Fin nO) :
    (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).vecAt t o' =
      if t.val ≤ h.stop then ℓ t.val o' else 0 := by
  unfold TrialRecord.vecAt
  show (match (if t.val ≤ h.stop then some (Rcv.soft nΩ K (ξ t.val) (ℓ t.val) : Rcv nS nO)
      else none) with
    | some rc => rc.vec
    | none => fun _ => 0) o' = _
  split_ifs <;> rfl

theorem softRunRecord_smoothedAt (t : Fin (H + 1)) (s : Fin nS) :
    (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).smoothedAt t s =
      if t.val ≤ h.stop then c.softRunEstimate β hT h t.val s else 0 := by
  unfold TrialRecord.smoothedAt
  show (match (if t.val ≤ h.stop then some (c.softRunEstimate β hT h t.val) else none) with
    | some x => x
    | none => fun _ => 0) s = _
  split_ifs <;> rfl

/-- The likelihood counts after the soft run. -/
theorem softRunAfter_a (s : Fin nS) (o' : Fin nO) :
    (c.softRunAfter β hT h ℓ hℓ ρ η hη).a.conc o' s =
      ρ.a.val * c.a.conc o' s +
        η * ∑ τ ∈ Finset.range (h.stop + 1), ℓ τ o' * c.softRunEstimate β hT h τ s := by
  unfold softRunAfter
  rw [learnForgetting_a, DirichletLearning.accumulate_conc]
  unfold Trial.softPairsUpTo
  rw [List.map_ofFn, List.sum_ofFn, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun τ => η * (ℓ τ o' * c.softRunEstimate β hT h τ s))]
  congr 1
  exact Finset.sum_congr rfl fun τ _ => by
    simp only [Function.comp]
    unfold softRunEstimate
    ring

/-! ### The record is valid -/

/-- **A soft run of a trial read from counts gives a valid record of the
trial**, exactly: every step run, the step at the stop, the chain between
steps, the model read from the counts, learning with forgetting from the
outcome vectors `ℓ`, and the stopping test. The hypotheses are that `out`
agrees with the run on the turns taken, and that at every step run some policy
with positive habit still has a belief. -/
private theorem softRunRecord_valid_direct (hout : h.Agrees out) (hlive : c.SoftLive β hT pol h) :
    (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).Valid 0 where
  step_iff := fun t => by
    show (if t.val ≤ h.stop then some (c.softRunStep β hT pol h out t) else none).isSome ↔
      t.val ≤ h.stop
    split_ifs with h' <;> simp [h']
  rcv_iff := fun t => by
    show (if t.val ≤ h.stop then some (Rcv.soft nΩ K (ξ t.val) (ℓ t.val) : Rcv nS nO)
      else none).isSome ↔ t.val ≤ h.stop
    split_ifs with h' <;> simp [h']
  smoothed_iff := fun t => by
    show (if t.val ≤ h.stop then some (c.softRunEstimate β hT h t.val) else none).isSome ↔
      t.val ≤ h.stop
    split_ifs with h' <;> simp [h']
  index := fun t r' hr => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη hr
    obtain ⟨β', act, handed, e⟩ := c.softRunStep_eq β hT pol h out t
    rw [e]; rfl
  same := fun t t' r₁ r₂ h₁ h₂ => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη h₁
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη h₂
    obtain ⟨β₁, act₁, handed₁, e₁⟩ := c.softRunStep_eq β hT pol h out t
    obtain ⟨β₂, act₂, handed₂, e₂⟩ := c.softRunStep_eq β hT pol h out t'
    rw [e₁, e₂]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  before := fun t r' rc ht hr hrc => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη hr
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_rcv β hT pol h ℓ hℓ out ρ η hη hrc
    exact c.softRunStep_validRcv β hT pol h ℓ out hout hlive t (Fin.lt_def.mp ht)
  atStop := fun r' rc hr hrc => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη hr
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_rcv β hT pol h ℓ hℓ out ρ η hη hrc
    exact c.softRunStep_validAtStop β hT pol h ℓ out hlive
  chain_none := fun t ht r₁ r₂ h₁ h₂ p hb => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη h₁
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη h₂
    obtain ⟨β₁, act₁, handed₁, e₁⟩ := c.softRunStep_eq β hT pol h out t
    obtain ⟨β₂, act₂, handed₂, e₂⟩ := c.softRunStep_eq β hT pol h out ⟨t.val + 1, by omega⟩
    rw [e₁] at hb
    rw [e₂]
    exact (c.trialOf β hT hd).softStepRecord_chain_none pol K hK ξ 0 t ht _ _ _ _ _ _ p hb
  chain_some := fun t ht r₁ r₂ h₁ h₂ p b hb => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη h₁
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη h₂
    obtain ⟨β₁, act₁, handed₁, e₁⟩ := c.softRunStep_eq β hT pol h out t
    obtain ⟨β₂, act₂, handed₂, e₂⟩ := c.softRunStep_eq β hT pol h out ⟨t.val + 1, by omega⟩
    rw [e₁] at hb
    obtain ⟨pr, hpr, hval⟩ :=
      (c.trialOf β hT hd).softStepRecord_chain_some pol K hK ξ 0 t ht β₁ β₂ act₁ act₂ handed₁
        handed₂ p b hb
    refine ⟨pr, by rw [e₂]; exact hpr, fun s' => ?_⟩
    have e : pr s' = ∑ s, b s * (c.softRunStep β hT pol h out t).B
        ((c.softRunStep β hT pol h out t).policy p ⟨t.val, ht⟩) s s' := by
      rw [e₁]; exact hval s'
    rw [e]
    simp
  chain_F := fun t ht r₁ r₂ h₁ h₂ p => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη h₁
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη h₂
    obtain ⟨β₁, act₁, handed₁, e₁⟩ := c.softRunStep_eq β hT pol h out t
    obtain ⟨β₂, act₂, handed₂, e₂⟩ := c.softRunStep_eq β hT pol h out ⟨t.val + 1, by omega⟩
    rw [e₁, e₂]
    exact (c.trialOf β hT hd).softStepRecord_chain_F pol K hK ξ 0 t ht _ _ _ _ _ _ p
  counts_pos := ⟨fun s o' => c.a.pos o' s, c.c_pos, c.d_pos, fun p => c.e.nonneg (pol p)⟩
  model_A := fun t r' hr s o' => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη hr
    obtain ⟨β', act, handed, e⟩ := c.softRunStep_eq β hT pol h out t
    rw [e]
    cases hd <;> exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  model_C := fun t r' hr τ o' => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη hr
    obtain ⟨β', act, handed, e⟩ := c.softRunStep_eq β hT pol h out t
    rw [e]
    cases hd <;> exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  model_D := fun hnone t r' hr s => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη hr
    obtain ⟨β', act, handed, e⟩ := c.softRunStep_eq β hT pol h out t
    rw [e]
    cases hd with
    | none => exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
    | some h' => exact absurd hnone (by simp [softRunRecord])
  handed_D := fun d hd' => by
    cases hd with
    | none => exact absurd hd' (by simp [softRunRecord])
    | some h' =>
      obtain rfl : h'.first.p = d := Option.some.inj hd'
      refine ⟨⟨h'.first.nonneg, by simp [h'.first.sum_one]⟩, fun t r' hr => ?_⟩
      obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη hr
      obtain ⟨β', act, handed, e⟩ := c.softRunStep_eq β hT pol h out t
      rw [e]; rfl
  model_E := fun t r' hr p => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη hr
    obtain ⟨β', act, handed, e⟩ := c.softRunStep_eq β hT pol h out t
    rw [e]
    cases hd <;> rfl
  eta_nonneg := ⟨hη, hη, hη⟩
  omega_rate := ⟨⟨ρ.a.pos, ρ.a.le_one⟩, ⟨ρ.c.pos, ρ.c.le_one⟩, ⟨ρ.d.pos, ρ.d.le_one⟩,
    ⟨ρ.e.pos, ρ.e.le_one⟩⟩
  smoothed_dist := fun t x' hx => by
    have h' : (if t.val ≤ h.stop then some (c.softRunEstimate β hT h t.val) else none) =
      some x' := hx
    split_ifs at h' with hle
    obtain rfl := Option.some.inj h'
    refine ⟨fun s => (c.trialOf β hT hd).softStateEstimateUpTo_nonneg _ _ _ _ _ _ s, ?_⟩
    rw [c.softRunEstimate_sum β hT pol h ℓ out hlive t.val hle]
    simp
  smoothed_stop := fun r' x' hr hx s => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη hr
    have h' : (if h.stop ≤ h.stop then some (c.softRunEstimate β hT h h.stop)
      else none) = some x' := hx
    rw [if_pos le_rfl] at h'
    obtain rfl := Option.some.inj h'
    rw [c.softRunEstimate_stop β hT pol h ℓ out hlive s]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  learn_a := fun s o' => by
    have e : ∀ t : Fin (H + 1), (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).vecAt t o' *
        (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).smoothedAt t s =
        if t.val ≤ h.stop then ℓ t.val o' * c.softRunEstimate β hT h t.val s else 0 := fun t => by
      rw [softRunRecord_vecAt, softRunRecord_smoothedAt]
      split_ifs <;> simp
    simp only [e]
    rw [sum_fin_upTo h.stop_le (fun τ => ℓ τ o' * c.softRunEstimate β hT h τ s)]
    show |(c.softRunAfter β hT h ℓ hℓ ρ η hη).a.conc o' s - _| ≤ 0
    rw [softRunAfter_a]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  learn_c := fun o' => by
    simp only [softRunRecord_vecAt]
    rw [sum_fin_upTo h.stop_le (fun τ => ℓ τ o')]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  learn_d := fun s => by
    rw [softRunRecord_smoothedAt]
    simp only [Fin.val_zero, Nat.zero_le, if_true]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  learn_e := fun r' hr p => by
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol h ℓ hℓ out ρ η hη hr
    have e : (c.softRunStep β hT pol h out
        (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).stop).posterior p =
        (c.trialOf β hT hd).softPosteriorAt K hK ξ h.stopTemperature h.stop (pol p) := by
      unfold softRunStep
      rw [dif_neg (by show ¬ h.stop < h.stop; exact lt_irrefl _)]
      rfl
    rw [e]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  test_iff := fun t => by
    show (if t.val ≤ h.stop then some _ else none : Option ℝ).isSome ↔ t.val ≤ h.stop
    split_ifs with h' <;> simp [h']
  test_met := fun hlt v hv => by
    have h' : (if h.stop ≤ h.stop then
      some (f ((c.trialOf β hT hd).softStateEstimateUpTo K hK ξ (h.temperatureAt h.stop)
        h.stop 0)) else none) = some v := hv
    rw [if_pos le_rfl] at h'
    obtain rfl := Option.some.inj h'
    unfold Trial.Stopped.temperatureAt
    rw [dif_neg (lt_irrefl _)]
    exact h.met hlt
  test_not_before := fun t v ht hv => by
    have ht' : t.val < h.stop := Fin.lt_def.mp ht
    have h' : (if t.val ≤ h.stop then
      some (f ((c.trialOf β hT hd).softStateEstimateUpTo K hK ξ (h.temperatureAt t.val)
        t.val 0)) else none) = some v := hv
    rw [if_pos ht'.le] at h'
    obtain rfl := Option.some.inj h'
    unfold Trial.Stopped.temperatureAt
    rw [dif_pos ht']
    exact not_le.mp (h.not_before t.val ht')

/-- The run clauses follow from the theorem for an arbitrary trial. -/
theorem softRunRecord_runValid (hout : h.Agrees out) (hlive : c.SoftLive β hT pol h) :
    (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).RunValid 0 := by
  change ((c.trialOf β hT hd).stoppedRecord pol K hK ξ h ℓ out
    (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη)).RunValid 0
  apply (c.trialOf β hT hd).stoppedRecord_runValid pol K hK ξ h ℓ out
  · exact c.trial_C β hT
  · exact hout
  · intro t ht
    exact c.softLive_trial β hT pol h hlive t ht
  · intro d hd'
    cases hd with
    | none => exact absurd hd' (by simp [softRunRecord])
    | some hd =>
      obtain rfl : hd.first.p = d := Option.some.inj hd'
      exact ⟨⟨hd.first.nonneg, by simp [hd.first.sum_one]⟩, rfl⟩

/-- The count-table clauses for the single-kind record. -/
theorem softRunRecord_countsValid (hout : h.Agrees out) (hlive : c.SoftLive β hT pol h) :
    (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).CountsValid 0 :=
  (c.softRunRecord_valid_direct β hT pol h ℓ hℓ out ρ η hη hout hlive).countsValid

/-- **A soft run read from counts is valid**, assembled from the generic run
part and the single-kind count-table part. -/
theorem softRunRecord_valid (hout : h.Agrees out) (hlive : c.SoftLive β hT pol h) :
    (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).Valid 0 :=
  (TrialRecord.valid_iff_runValid_and_countsValid
    (c.softRunRecord β hT pol h ℓ hℓ out ρ η hη)).mpr
    ⟨c.softRunRecord_runValid β hT pol h ℓ hℓ out ρ η hη hout hlive,
      c.softRunRecord_countsValid β hT pol h ℓ hℓ out ρ η hη hout hlive⟩

end Concentrations

end DarkTower.AIF

#print axioms DarkTower.AIF.Concentrations.softRunRecord_valid
