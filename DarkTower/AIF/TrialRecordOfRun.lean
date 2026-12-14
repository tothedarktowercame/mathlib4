import DarkTower.AIF.RunRecord
import DarkTower.AIF.TurnRecord
import DarkTower.AIF.Forgetting

/-!
# A run of a trial gives a valid record of the trial

Diagram queue DQ11 (`futon2 wm-defproject.clj`); design read by claude-11
(whistle r40 D2, 2026-12-14). `TurnRecord` proves that one step of `Turn`
gives a valid `StepRecord`. `RunRecord.TrialRecord.Valid` asks more of a
whole trial: the chain between steps, the step at the stop, the stopping
test, and learning. This module builds the record of a run and proves it
valid, exactly (tolerance 0).

The setting is a trial read from counts (`Concentrations.trial`), started
from its own first-state counts or from a first-state belief handed down
from a level above (`Concentrations.trialOf`; the record's `dHanded` says
which), with hard
observations, that ends on a test `f estimate ≤ χ` or at its planned length
(`StoppedRun`, DQ4), and whose counts are then forgotten once and learned
(`Concentrations.learnForgetting`, DQ6).

* `Smoothing.evidence_pos`: with a positive likelihood, stochastic transitions and a prior that is a distribution, the
  evidence is positive at every step.
* `Trial.beliefUnder_isSome_of_pos`: **with a positive likelihood every
  policy has a belief at every step.** A likelihood read from counts is
  positive, so in such a trial no policy is ever ruled out by an observation.
* `Concentrations.runRecord`: **the record of the run.** The step at `t`
  before the stop is `Trial.turnRecord`; at the stop it is the step at the
  stop's settled temperature with no action and nothing handed down; nothing
  is stored after the stop. What was received is the outcome observed. The
  end-of-run estimate about each step and the value of the test are `Stopping`'s
  (`softStateEstimateUpTo`). The counts before are the counts the trial was
  read from; the counts after are `learnForgetting`'s.
* `Concentrations.runRecord_valid`: **it is valid at tolerance 0**, given
  only that some policy has positive habit. (`Concentrations.e` is a habit
  and may be 0 on a policy; if it were 0 on all there would be no posterior.)
  The proof is assembled from `runRecord_runValid` and
  `runRecord_countsValid`; the hard record stores an outcome rather than a
  soft point vector, so its run proof remains the separate hard form.

## What each clause is proved from

* each step before the stop: `Trial.turnRecord_valid`;
* the step at the stop: the `toStepRecord_*` lemmas at the stop's settled
  temperature (`Trial.Stopped.settled`);
* the chain: `Trial.recPrior` and `Trial.recFBefore` at `t + 1` read `Turn`'s
  belief and `F` at `t`, so the chain holds as equalities;
* the model: `Concentrations.model`, `preference`, `trial` by definition;
* learning: `learnForgetting_c`, `_d`, `_e`, and `accumulate_conc` for the
  likelihood counts;
* the end-of-run estimates are distributions: `Smoothing.smoothed_sum`, the
  evidence being positive, and the posterior over policies summing to 1;
* the estimate about the stop step is the stop step's state estimate
  (`runEstimate_stop`): with no later observation each policy's smoothed
  belief is its belief (`Trial.softSmoothedMassUpTo_self`);
* the test: `Trial.Stopped.met` and `not_before`.

## Declared

* Observations are outcomes. A step that receives a soft vector or nothing
  is not covered, and so neither is the upper level of two levels, which
  receives soft vectors (`TwoLevelRecord`), nor the per-kind tables
  (`TrialKinds`). The live two-level War Machine is in that remainder.
* `out` gives a result for every planned turn and must agree with the run on
  the turns taken (`Trial.Stopped.Agrees`); what is handed down at a step is
  computed from it.
* The test is `f estimate ≤ χ` for a function `f`; the paper's is the
  entropy. That is what `TrialRecord` can hold (a value and a bound).
-/

namespace DarkTower.AIF

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

set_option linter.unusedSectionVars false

/-- A nonnegative function that sums to one is positive somewhere. -/
theorem exists_pos_of_sum_one {S : Type*} [Fintype S] {g : S → ℝ} (h0 : ∀ s, 0 ≤ g s)
    (h1 : ∑ s, g s = 1) : ∃ s, 0 < g s := by
  by_contra hne
  push_neg at hne
  have : ∑ s, g s = 0 := Finset.sum_eq_zero fun s _ => le_antisymm (hne s) (h0 s)
  rw [this] at h1
  exact zero_ne_one h1

namespace Smoothing

variable {S O : Type*} [Fintype S] (A : S → O → ℝ) (B : ℕ → S → S → ℝ) (q₀ : S → ℝ)
  (o : ℕ → O)

/-- With a positive likelihood, some state has positive
forward mass at every step. -/
theorem exists_fwd_pos (hA : ∀ s o', 0 < A s o') (hB : ∀ τ s s', 0 ≤ B τ s s')
    (hB1 : ∀ τ s, ∑ s', B τ s s' = 1) (hq : ∀ s, 0 ≤ q₀ s) (hq1 : ∑ s, q₀ s = 1) :
    ∀ t, ∃ s, 0 < fwd A B q₀ o t s
  | 0 => by
    obtain ⟨s, hs⟩ := exists_pos_of_sum_one hq hq1
    exact ⟨s, mul_pos (hA s (o 0)) hs⟩
  | t + 1 => by
    obtain ⟨s, hs⟩ := exists_fwd_pos hA hB hB1 hq hq1 t
    obtain ⟨s', hs'⟩ := exists_pos_of_sum_one (hB t s) (hB1 t s)
    refine ⟨s', mul_pos (hA s' (o (t + 1))) ?_⟩
    exact Finset.sum_pos' (fun z _ => mul_nonneg (hB t z s')
      (fwd_nonneg A B q₀ o (fun z t' => (hA z t').le) hB hq t z))
      ⟨s, Finset.mem_univ _, mul_pos hs' hs⟩

/-- **Then the evidence is positive at every step.** -/
theorem evidence_pos (hA : ∀ s o', 0 < A s o') (hB : ∀ τ s s', 0 ≤ B τ s s')
    (hB1 : ∀ τ s, ∑ s', B τ s s' = 1) (hq : ∀ s, 0 ≤ q₀ s) (hq1 : ∑ s, q₀ s = 1) (t : ℕ) :
    0 < evidence A B q₀ o t := by
  obtain ⟨s, hs⟩ := exists_fwd_pos A B q₀ o hA hB hB1 hq hq1 t
  exact Finset.sum_pos' (fun z _ => fwd_nonneg A B q₀ o (fun z t' => (hA z t').le) hB hq t z)
    ⟨s, Finset.mem_univ _, hs⟩

end Smoothing

namespace Trial

section General

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (x : Trial S O U T) (o : ℕ → O)

/-- An update through stochastic transitions on a positive likelihood is
never refused. -/
theorem bayesUpdate_isSome_of_pos (hA : ∀ s o', 0 < x.gen.model.A s o') (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (hB1 : ∀ s, ∑ s', B s s' = 1) (o' : O) (b : Belief S) :
    (bayesUpdate x.gen.model B hB o' b).isSome := by
  rw [Option.isSome_iff_ne_none, Ne, bayesUpdate_eq_none_iff]
  obtain ⟨z, hz⟩ := exists_pos_of_sum_one (predictedState_nonneg B b.p hB b.nonneg)
    (predictedState_sum B b.p hB1 b.sum_one)
  exact (Finset.sum_pos' (fun y _ => mul_nonneg (hA y o').le
    (predictedState_nonneg B b.p hB b.nonneg y)) ⟨z, Finset.mem_univ _, mul_pos (hA z o') hz⟩).ne'

/-- **With a positive likelihood every policy has a belief at every step.** -/
theorem beliefUnder_isSome_of_pos (hA : ∀ s o', 0 < x.gen.model.A s o') (π : Policy U T) :
    ∀ t, (x.beliefUnder o π t).isSome
  | 0 => x.bayesUpdate_isSome_of_pos hA noTransition noTransition_nonneg
      (fun s => by simp [noTransition]) (o 0) _
  | t + 1 => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (beliefUnder_isSome_of_pos hA π t)
    rw [x.beliefUnder_succ o π t hb]
    exact x.bayesUpdate_isSome_of_pos hA _ _ (x.gen.model.B_rowsum _) _ _

variable [Fintype U]

/-- On certain outcomes the posterior `Stopping` reads at a step is `Turn`'s. -/
theorem softPosteriorAt_point (β : PolicyTemperature) (n : ℕ) (π : Policy U T) :
    x.softPosteriorAt x.gen.model.A x.gen.model.A_nonneg (pointStream o) β n π =
      (x.policyPosterior o β n π).toReal := by
  have hb : x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream o) =
      x.beliefUnder o := by
    funext π t; exact x.softBeliefUnder_point o π t
  have hF : x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream o) =
      x.freeEnergy o := by
    funext π t; exact x.softFreeEnergy_point o π t
  unfold softPosteriorAt
  rw [hb, hF]
  rfl

/-- On certain outcomes precision settled from soft perception is `Turn`'s. -/
theorem settledFrom_point (β : PolicyTemperature) (n : ℕ)
    (h : x.SettledFrom (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream o))
      (x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream o)) β n) :
    x.PrecisionSettled o β n := by
  have hb : x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream o) =
      x.beliefUnder o := by
    funext π t; exact x.softBeliefUnder_point o π t
  have hF : x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream o) =
      x.freeEnergy o := by
    funext π t; exact x.softFreeEnergy_point o π t
  rw [hb, hF] at h
  exact h

/-- **With a positive likelihood, the mass each policy's smoothed belief
gives the states sums to 1**: no policy is ruled out. -/
theorem sum_softSmoothedMassUpTo_of_pos (hA : ∀ s o', 0 < x.gen.model.A s o') (n : ℕ)
    (π : Policy U T) (τ : ℕ) :
    ∑ s, x.softSmoothedMassUpTo x.gen.model.A (pointStream o) n π τ s = 1 := by
  have hpos := Smoothing.evidence_pos (streamLikelihood x.gen.model.A (pointStream o))
    (fun τ' => x.gen.model.B (x.actionAt π τ')) x.gen.model.q₀ id
    (fun s t => by
      show 0 < softLikelihood x.gen.model.A (pointStream o t) s
      unfold pointStream
      rw [softLikelihood_point]
      exact hA s (o t))
    (fun _ => x.gen.model.B_nonneg _) (fun _ => x.gen.model.B_rowsum _)
    x.gen.model.q₀_nonneg x.gen.model.q₀_sum (τ + (n - τ))
  unfold softSmoothedMassUpTo
  simp only [if_neg hpos.ne']
  exact Smoothing.smoothed_sum _ _ _ _ τ (n - τ) hpos.ne'

/-- On certain outcomes the forward quantity read from the stream is the
trial's. -/
theorem fwd_pointStream (π : Policy U T) : ∀ (t : ℕ) (s : S),
    Smoothing.fwd (streamLikelihood x.gen.model.A (pointStream o))
      (fun τ' => x.gen.model.B (x.actionAt π τ')) x.gen.model.q₀ id t s = x.fwd o π t s
  | 0, s => by
    show softLikelihood x.gen.model.A (pointStream o 0) s * x.gen.model.q₀ s =
      x.gen.model.A s (o 0) * x.gen.model.q₀ s
    unfold pointStream
    rw [softLikelihood_point]
  | t + 1, s' => by
    show softLikelihood x.gen.model.A (pointStream o (t + 1)) s' *
        ∑ s, x.gen.model.B (x.actionAt π t) s s' *
          Smoothing.fwd (streamLikelihood x.gen.model.A (pointStream o))
            (fun τ' => x.gen.model.B (x.actionAt π τ')) x.gen.model.q₀ id t s =
      x.gen.model.A s' (o (t + 1)) * ∑ s, x.gen.model.B (x.actionAt π t) s s' * x.fwd o π t s
    unfold pointStream
    rw [softLikelihood_point]
    congr 1
    exact Finset.sum_congr rfl fun s _ => congrArg _ (fwd_pointStream π t s)

/-- **With no later observation the smoothed mass is the belief**: at the
step a run has reached, each policy's smoothed belief about that step is its
belief there. -/
theorem softSmoothedMassUpTo_self (π : Policy U T) (n : ℕ) (s : S) {b : Belief S}
    (hb : x.beliefUnder o π n = some b) :
    x.softSmoothedMassUpTo x.gen.model.A (pointStream o) n π n s = b.p s := by
  obtain ⟨hpos, hp⟩ := x.beliefUnder_eq_fwd o π n b hb
  have hev : Smoothing.evidence (streamLikelihood x.gen.model.A (pointStream o))
      (fun τ' => x.gen.model.B (x.actionAt π τ')) x.gen.model.q₀ id n = x.evidence o π n := by
    unfold Smoothing.evidence Trial.evidence Smoothing.evidence
    exact Finset.sum_congr rfl fun z _ => x.fwd_pointStream o π n z
  unfold softSmoothedMassUpTo
  simp only [Nat.sub_self, Nat.add_zero]
  rw [if_neg (by rw [hev]; exact hpos.ne'), Smoothing.smoothed_zero, hev, fwd_pointStream, hp]

end General

end Trial

/-- A sum over the steps of a trial of a function that is 0 after step `n`
is the sum over the steps up to `n`. -/
theorem sum_fin_upTo {H n : ℕ} (hn : n ≤ H) (g : ℕ → ℝ) :
    ∑ t : Fin (H + 1), (if t.val ≤ n then g t.val else 0) = ∑ τ ∈ Finset.range (n + 1), g τ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ n then g i else 0) (H + 1),
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-! ## The chain between two steps of `Turn` -/

namespace Trial

variable {nP nS nO nU H : ℕ} (x : Trial (Fin nS) (Fin nO) (Fin nU) H)
  (pol : Fin nP ≃ Policy (Fin nU) H) (o : ℕ → Fin nO) (t : Fin (H + 1)) (ht : t.val < H)
  (β β' : PolicyTemperature) (act act' : Option (Fin nU)) (handed handed' : Option (Fin nO → ℝ))

/-- A policy with no belief at a step has no prior at the next. -/
theorem toStepRecord_chain_none (p : Fin nP)
    (hb : (x.toStepRecord pol o t β act handed).belief p = none) :
    (x.toStepRecord pol o ⟨t.val + 1, by omega⟩ β' act' handed').priorUnder p = none := by
  have hb' : (x.beliefUnder o (pol p) t.val).map (·.p) = none := hb
  rw [Option.map_eq_none_iff] at hb'
  show (x.beliefUnder o (pol p) t.val).map
    (fun b => predictedState (x.gen.model.B (x.actionAt (pol p) t.val)) b.p) = none
  rw [hb']; rfl

/-- The prior at the next step is the belief pushed through the policy's
action, as an equality. -/
theorem toStepRecord_chain_some (p : Fin nP) (b : Fin nS → ℝ)
    (hb : (x.toStepRecord pol o t β act handed).belief p = some b) :
    ∃ pr, (x.toStepRecord pol o ⟨t.val + 1, by omega⟩ β' act' handed').priorUnder p = some pr ∧
      ∀ s', pr s' = ∑ s, b s * x.gen.model.B (pol p ⟨t.val, ht⟩) s s' := by
  have hb' : (x.beliefUnder o (pol p) t.val).map (·.p) = some b := hb
  obtain ⟨bb, hbb, rfl⟩ := Option.map_eq_some_iff.mp hb'
  refine ⟨predictedState (x.gen.model.B (x.actionAt (pol p) t.val)) bb.p, ?_, fun s' => ?_⟩
  · show (x.beliefUnder o (pol p) t.val).map
      (fun b => predictedState (x.gen.model.B (x.actionAt (pol p) t.val)) b.p) = some _
    rw [hbb]; rfl
  · unfold predictedState actionAt
    rw [policySeq_lt x.horizon_pos (pol p) t.val ht]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _

/-- `F` before the next step is `F` at this one. -/
theorem toStepRecord_chain_F (p : Fin nP) :
    (x.toStepRecord pol o ⟨t.val + 1, by omega⟩ β' act' handed').FBefore p =
      ((x.toStepRecord pol o t β act handed).F p).value := rfl

end Trial

/-! ## The record of a run -/

namespace Concentrations

variable {nP nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (c : Concentrations (Fin nS) (Fin nO) (Fin nU) H) (β : PolicyTemperature) (hT : 0 < H)

/-- The trial the counts give, started from the first-state belief handed
down where there is one (`Level.ofStoppingTrial`, `ofForgettingTrial`), and
from the counts' own otherwise. -/
noncomputable def trialOf (hd : Option (HandedDown (Fin nS))) :
    Trial (Fin nS) (Fin nO) (Fin nU) H :=
  match hd with
  | none => c.trial β hT
  | some h => (c.trial β hT).withInitial h.first.p h.first.nonneg h.first.sum_one

variable {hd : Option (HandedDown (Fin nS))}
  (pol : Fin nP ≃ Policy (Fin nU) H) {f : (Fin nS → ℝ) → ℝ} {χ : ℝ}
  (r : StoppedRun (c.trialOf β hT hd) fun p => f p ≤ χ) (out : Fin H → TurnOutput (Fin nU))
  (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)

/-- The estimate of the state at step `τ` once the run has stopped. -/
noncomputable def runEstimate (τ : ℕ) : Fin nS → ℝ :=
  (c.trialOf β hT hd).softStateEstimateUpTo (c.trialOf β hT hd).gen.model.A
    (c.trialOf β hT hd).gen.model.A_nonneg (pointStream r.obs) r.halt.stopTemperature r.halt.stop τ

/-- The record of step `t` of the run: `Trial.turnRecord` before the stop;
at the stop, the step at the stop's temperature with no action and nothing
handed down. -/
noncomputable def runStep (t : Fin (H + 1)) : StepRecord nP nS nO nU H :=
  if ht : t.val < r.halt.stop then
    (c.trialOf β hT hd).turnRecord pol r.obs t (lt_of_lt_of_le ht r.halt.stop_le) out
  else (c.trialOf β hT hd).toStepRecord pol r.obs t r.halt.stopTemperature none none

/-- The counts after the run: forgotten once, then learned from the steps
run. -/
noncomputable def runAfter : Concentrations (Fin nS) (Fin nO) (Fin nU) H :=
  c.learnForgetting ρ (c.trialOf β hT hd) η hη (c.trialOf β hT hd).gen.model.A
    (c.trialOf β hT hd).gen.model.A_nonneg (pointStream r.obs) (pointStream r.obs)
    (pointStream_nonneg r.obs) r.halt.stopTemperature r.halt.stop

/-- **The record of a run of a trial read from counts.** -/
noncomputable def runRecord : TrialRecord nP nS nO nU H where
  stop := ⟨r.halt.stop, Nat.lt_succ_of_le r.halt.stop_le⟩
  step := fun t => if t.val ≤ r.halt.stop then some (c.runStep β hT pol r out t) else none
  rcv := fun t => if t.val ≤ r.halt.stop then some (.said (r.obs t.val)) else none
  smoothed := fun t => if t.val ≤ r.halt.stop then some (c.runEstimate β hT r t.val) else none
  etaA := η
  etaC := η
  etaE := η
  omegaA := ρ.a.val
  omegaC := ρ.c.val
  omegaD := ρ.d.val
  omegaE := ρ.e.val
  testValue := fun t =>
    if t.val ≤ r.halt.stop then
      some (f ((c.trialOf β hT hd).softStateEstimateUpTo (c.trialOf β hT hd).gen.model.A
        (c.trialOf β hT hd).gen.model.A_nonneg (pointStream r.obs) (r.halt.temperatureAt t.val)
        t.val 0))
    else none
  testBound := χ
  aBefore := fun s o' => c.a.conc o' s
  aAfter := fun s o' => (c.runAfter β hT r ρ η hη).a.conc o' s
  cBefore := c.c
  cAfter := (c.runAfter β hT r ρ η hη).c
  dBefore := c.d
  dAfter := (c.runAfter β hT r ρ η hη).d
  eBefore := fun p => c.e.weight (pol p)
  eAfter := fun p => (c.runAfter β hT r ρ η hη).e.weight (pol p)
  dHanded := hd.map fun h => h.first.p

/-! ### What the trial has from its counts -/

/-- The likelihood read from counts is positive. -/
theorem trial_A_pos (s : Fin nS) (o' : Fin nO) : 0 < (c.trialOf β hT hd).gen.model.A s o' := by
  cases hd <;> exact
    div_pos (c.a.pos o' s) (Finset.sum_pos (fun o'' _ => c.a.pos o'' s) Finset.univ_nonempty)

/-- The preference read from counts is a positive distribution at each step. -/
theorem trial_C (τ : ℕ) (_ : τ ≤ H) :
    (∀ o', 0 < (c.trialOf β hT hd).gen.C.mass τ o') ∧
      ∑ o', (c.trialOf β hT hd).gen.C.mass τ o' = 1 := by
  cases hd <;> exact ⟨c.preference_pos τ, c.preference_isCanonical τ⟩

/-- Where some policy has positive habit, some policy is live at every step. -/
theorem trial_live (hE : ∃ π, 0 < c.e.weight π) (o : ℕ → Fin nO) (t : ℕ) :
    ∃ p, 0 < (c.trialOf β hT hd).gen.E.weight (pol p) ∧
      ((c.trialOf β hT hd).beliefUnder o (pol p) t).isSome := by
  obtain ⟨π, hπ⟩ := hE
  refine ⟨pol.symm π, ?_, (c.trialOf β hT hd).beliefUnder_isSome_of_pos o (c.trial_A_pos β hT) _ t⟩
  rw [Equiv.apply_symm_apply]
  cases hd <;> exact hπ

/-! ### The steps -/

theorem runStep_eq (t : Fin (H + 1)) :
    ∃ β' act handed, c.runStep β hT pol r out t =
      (c.trialOf β hT hd).toStepRecord pol r.obs t β' act handed := by
  unfold runStep
  split_ifs with ht
  · exact ⟨_, _, _, rfl⟩
  · exact ⟨_, _, _, rfl⟩

theorem eq_of_runRecord_step {t : Fin (H + 1)} {r' : StepRecord nP nS nO nU H}
    (h : (c.runRecord β hT pol r out ρ η hη).step t = some r') :
    t.val ≤ r.halt.stop ∧ r' = c.runStep β hT pol r out t := by
  have h' : (if t.val ≤ r.halt.stop then some (c.runStep β hT pol r out t) else none) =
    some r' := h
  split_ifs at h' with hle
  exact ⟨hle, (Option.some.inj h').symm⟩

theorem eq_of_runRecord_rcv {t : Fin (H + 1)} {rc : Rcv nS nO}
    (h : (c.runRecord β hT pol r out ρ η hη).rcv t = some rc) :
    t.val ≤ r.halt.stop ∧ rc = .said (r.obs t.val) := by
  have h' : (if t.val ≤ r.halt.stop then some (Rcv.said (r.obs t.val)) else none) = some rc := h
  split_ifs at h' with hle
  exact ⟨hle, (Option.some.inj h').symm⟩

/-- **Each step before the stop is a valid step for the outcome observed.** -/
theorem runStep_validRcv (hout : r.halt.Agrees out) (hE : ∃ π, 0 < c.e.weight π)
    (t : Fin (H + 1)) (ht : t.val < r.halt.stop) :
    (c.runStep β hT pol r out t).ValidRcv (.said (r.obs t.val)) 0 := by
  unfold runStep
  rw [dif_pos ht]
  have hy : (c.trialOf β hT hd).Yields r.obs t.val (lt_of_lt_of_le ht r.halt.stop_le)
      (out ⟨t.val, lt_of_lt_of_le ht r.halt.stop_le⟩) := by
    rw [hout t.val ht]
    exact ((c.trialOf β hT hd).softYields_point r.obs t.val _ _).mp (r.halt.yields t.val ht)
  exact (StepRecord.validRcv_said_iff _ 0).mpr
    ((c.trialOf β hT hd).turnRecord_valid pol r.obs t _ out hy (c.trial_C β hT)
      (c.trial_live β hT pol hE r.obs t.val))

/-- **The step at the stop is a valid stopping step.** -/
theorem runStep_validAtStop (hE : ∃ π, 0 < c.e.weight π) :
    (c.runStep β hT pol r out ⟨r.halt.stop, Nat.lt_succ_of_le r.halt.stop_le⟩).ValidAtStop
      (.said (r.obs r.halt.stop)) 0 := by
  unfold runStep
  rw [dif_neg (lt_irrefl _)]
  exact
    { model := (c.trialOf β hT hd).toStepRecord_model pol r.obs _ _ _ _
      preference := (c.trialOf β hT hd).toStepRecord_preference pol r.obs _ _ _ _ (c.trial_C β hT)
      belief := (StepRecord.beliefValidWith_said_iff _ 0).mpr
        ((c.trialOf β hT hd).toStepRecord_belief pol r.obs _ _ _ _)
      g := (c.trialOf β hT hd).toStepRecord_g pol r.obs _ _ _ _ fun τ hτ => (c.trial_C β hT τ hτ).1
      posterior := (c.trialOf β hT hd).toStepRecord_posterior pol r.obs _ _ _ _
        (fun τ hτ => (c.trial_C β hT τ hτ).1) (c.trial_live β hT pol hE r.obs _)
        ((c.trialOf β hT hd).settledFrom_point r.obs _ _ r.halt.settled)
      estimate := fun s => by
        simp only [Trial.beliefMass_toStepRecord]
        exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
      no_action := rfl
      nothing_handed := rfl
      obs_said := fun o' h => Rcv.said.inj h }

include pol out in
/-- The posterior over policies at the stop sums to 1. -/
theorem sum_policyPosterior_stop (hE : ∃ π, 0 < c.e.weight π) :
    ∑ π, ((c.trialOf β hT hd).policyPosterior r.obs r.halt.stopTemperature r.halt.stop π).toReal =
      1 := by
  have h := ((c.runStep_validAtStop β hT pol r out hE).posterior.posterior_dist).2
  unfold runStep at h
  rw [dif_neg (lt_irrefl _)] at h
  have h' : |∑ p, ((c.trialOf β hT hd).policyPosterior r.obs r.halt.stopTemperature r.halt.stop
      (pol p)).toReal - 1| ≤ 0 := h
  rw [← Equiv.sum_comp pol]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h' (abs_nonneg _)))

include pol out in
/-- **The end-of-run estimate about each step is a distribution.** -/
theorem runEstimate_sum (hE : ∃ π, 0 < c.e.weight π) (τ : ℕ) :
    ∑ s, c.runEstimate β hT r τ s = 1 := by
  unfold runEstimate Trial.softStateEstimateUpTo
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,
    (c.trialOf β hT hd).sum_softSmoothedMassUpTo_of_pos r.obs (c.trial_A_pos β hT), mul_one,
    Trial.softPosteriorAt_point]
  exact c.sum_policyPosterior_stop β hT pol r out hE

/-- **The end-of-run estimate about the stop step is the stop step's state
estimate.** -/
theorem runEstimate_stop (s : Fin nS) :
    c.runEstimate β hT r r.halt.stop s =
      (c.runStep β hT pol r out ⟨r.halt.stop, Nat.lt_succ_of_le r.halt.stop_le⟩).stateEstimate
        s := by
  unfold runStep
  rw [dif_neg (lt_irrefl _)]
  show _ = ∑ p, ((c.trialOf β hT hd).policyPosterior r.obs r.halt.stopTemperature r.halt.stop
      (pol p)).toReal *
    (match (c.trialOf β hT hd).beliefUnder r.obs (pol p) r.halt.stop with
     | some b => b.p s
     | none => 0)
  unfold runEstimate Trial.softStateEstimateUpTo
  rw [← Equiv.sum_comp pol]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    ((c.trialOf β hT hd).beliefUnder_isSome_of_pos r.obs (c.trial_A_pos β hT) (pol p) r.halt.stop)
  rw [Trial.softPosteriorAt_point, (c.trialOf β hT hd).softSmoothedMassUpTo_self r.obs (pol p) _ s hb,
    hb]

/-! ### Learning -/

theorem runRecord_vecAt (t : Fin (H + 1)) (o' : Fin nO) :
    (c.runRecord β hT pol r out ρ η hη).vecAt t o' =
      if t.val ≤ r.halt.stop then pointStream r.obs t.val o' else 0 := by
  unfold TrialRecord.vecAt
  show (match (if t.val ≤ r.halt.stop then some (Rcv.said (r.obs t.val) : Rcv nS nO)
      else none) with
    | some rc => rc.vec
    | none => fun _ => 0) o' = _
  split_ifs <;> rfl

theorem runRecord_smoothedAt (t : Fin (H + 1)) (s : Fin nS) :
    (c.runRecord β hT pol r out ρ η hη).smoothedAt t s =
      if t.val ≤ r.halt.stop then c.runEstimate β hT r t.val s else 0 := by
  unfold TrialRecord.smoothedAt
  show (match (if t.val ≤ r.halt.stop then some (c.runEstimate β hT r t.val) else none) with
    | some x => x
    | none => fun _ => 0) s = _
  split_ifs <;> rfl

/-- The likelihood counts after the run. -/
theorem runAfter_a (s : Fin nS) (o' : Fin nO) :
    (c.runAfter β hT r ρ η hη).a.conc o' s =
      ρ.a.val * c.a.conc o' s +
        η * ∑ τ ∈ Finset.range (r.halt.stop + 1),
          pointStream r.obs τ o' * c.runEstimate β hT r τ s := by
  unfold runAfter
  rw [learnForgetting_a, DirichletLearning.accumulate_conc]
  unfold Trial.softPairsUpTo
  rw [List.map_ofFn, List.sum_ofFn, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range
      (fun τ => η * (pointStream r.obs τ o' * c.runEstimate β hT r τ s))]
  congr 1
  exact Finset.sum_congr rfl fun τ _ => by
    simp only [Function.comp]
    unfold runEstimate
    ring

/-! ### The record is valid -/

/-- **A run of a trial read from counts gives a valid record of the trial**,
exactly: every step run, the step at the stop, the chain between steps, the
model read from the counts, learning with forgetting, and the stopping test.
The only hypothesis on the counts is that some policy has positive habit. -/
private theorem runRecord_valid_direct (hout : r.halt.Agrees out) (hE : ∃ π, 0 < c.e.weight π) :
    (c.runRecord β hT pol r out ρ η hη).Valid 0 where
  step_iff := fun t => by
    show (if t.val ≤ r.halt.stop then some (c.runStep β hT pol r out t) else none).isSome ↔ t.val ≤ r.halt.stop
    split_ifs with h <;> simp [h]
  rcv_iff := fun t => by
    show (if t.val ≤ r.halt.stop then some (Rcv.said (r.obs t.val)) else none).isSome ↔ t.val ≤ r.halt.stop
    split_ifs with h <;> simp [h]
  smoothed_iff := fun t => by
    show (if t.val ≤ r.halt.stop then some (c.runEstimate β hT r t.val) else none).isSome ↔ t.val ≤ r.halt.stop
    split_ifs with h <;> simp [h]
  index := fun t r' hr => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη hr
    obtain ⟨β', act, handed, e⟩ := c.runStep_eq β hT pol r out t
    rw [e]; rfl
  same := fun t t' r₁ r₂ h₁ h₂ => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη h₁
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη h₂
    obtain ⟨β₁, act₁, handed₁, e₁⟩ := c.runStep_eq β hT pol r out t
    obtain ⟨β₂, act₂, handed₂, e₂⟩ := c.runStep_eq β hT pol r out t'
    rw [e₁, e₂]
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩
  before := fun t r' rc ht hr hrc => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη hr
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_rcv β hT pol r out ρ η hη hrc
    exact c.runStep_validRcv β hT pol r out hout hE t (Fin.lt_def.mp ht)
  atStop := fun r' rc hr hrc => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη hr
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_rcv β hT pol r out ρ η hη hrc
    exact c.runStep_validAtStop β hT pol r out hE
  chain_none := fun t ht r₁ r₂ h₁ h₂ p hb => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη h₁
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη h₂
    obtain ⟨β₁, act₁, handed₁, e₁⟩ := c.runStep_eq β hT pol r out t
    obtain ⟨β₂, act₂, handed₂, e₂⟩ := c.runStep_eq β hT pol r out ⟨t.val + 1, by omega⟩
    rw [e₁] at hb
    rw [e₂]
    exact (c.trialOf β hT hd).toStepRecord_chain_none pol r.obs t ht _ _ _ _ _ _ p hb
  chain_some := fun t ht r₁ r₂ h₁ h₂ p b hb => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη h₁
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη h₂
    obtain ⟨β₁, act₁, handed₁, e₁⟩ := c.runStep_eq β hT pol r out t
    obtain ⟨β₂, act₂, handed₂, e₂⟩ := c.runStep_eq β hT pol r out ⟨t.val + 1, by omega⟩
    rw [e₁] at hb
    obtain ⟨pr, hpr, hval⟩ :=
      (c.trialOf β hT hd).toStepRecord_chain_some pol r.obs t ht β₁ β₂ act₁ act₂ handed₁ handed₂ p b hb
    refine ⟨pr, by rw [e₂]; exact hpr, fun s' => ?_⟩
    have e : pr s' = ∑ s, b s * (c.runStep β hT pol r out t).B
        ((c.runStep β hT pol r out t).policy p ⟨t.val, ht⟩) s s' := by
      rw [e₁]; exact hval s'
    rw [e]
    simp
  chain_F := fun t ht r₁ r₂ h₁ h₂ p => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη h₁
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη h₂
    obtain ⟨β₁, act₁, handed₁, e₁⟩ := c.runStep_eq β hT pol r out t
    obtain ⟨β₂, act₂, handed₂, e₂⟩ := c.runStep_eq β hT pol r out ⟨t.val + 1, by omega⟩
    rw [e₁, e₂]
    exact (c.trialOf β hT hd).toStepRecord_chain_F pol r.obs t ht _ _ _ _ _ _ p
  counts_pos := ⟨fun s o' => c.a.pos o' s, c.c_pos, c.d_pos, fun p => c.e.nonneg (pol p)⟩
  model_A := fun t r' hr s o' => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη hr
    obtain ⟨β', act, handed, e⟩ := c.runStep_eq β hT pol r out t
    rw [e]
    cases hd <;> exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  model_C := fun t r' hr τ o' => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη hr
    obtain ⟨β', act, handed, e⟩ := c.runStep_eq β hT pol r out t
    rw [e]
    cases hd <;> exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  model_D := fun hnone t r' hr s => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη hr
    obtain ⟨β', act, handed, e⟩ := c.runStep_eq β hT pol r out t
    rw [e]
    cases hd with
    | none => exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
    | some h => exact absurd hnone (by simp [runRecord])
  handed_D := fun d hd' => by
    cases hd with
    | none => exact absurd hd' (by simp [runRecord])
    | some h =>
      obtain rfl : h.first.p = d := Option.some.inj hd'
      refine ⟨⟨h.first.nonneg, by simp [h.first.sum_one]⟩, fun t r' hr => ?_⟩
      obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη hr
      obtain ⟨β', act, handed, e⟩ := c.runStep_eq β hT pol r out t
      rw [e]; rfl
  model_E := fun t r' hr p => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη hr
    obtain ⟨β', act, handed, e⟩ := c.runStep_eq β hT pol r out t
    rw [e]
    cases hd <;> rfl
  eta_nonneg := ⟨hη, hη, hη⟩
  omega_rate := ⟨⟨ρ.a.pos, ρ.a.le_one⟩, ⟨ρ.c.pos, ρ.c.le_one⟩, ⟨ρ.d.pos, ρ.d.le_one⟩,
    ⟨ρ.e.pos, ρ.e.le_one⟩⟩
  smoothed_dist := fun t x' hx => by
    have h' : (if t.val ≤ r.halt.stop then some (c.runEstimate β hT r t.val) else none) =
      some x' := hx
    split_ifs at h' with hle
    obtain rfl := Option.some.inj h'
    refine ⟨fun s => (c.trialOf β hT hd).softStateEstimateUpTo_nonneg _ _ _ _ _ _ s, ?_⟩
    rw [c.runEstimate_sum β hT pol r out hE]
    simp
  smoothed_stop := fun r' x' hr hx s => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη hr
    have h' : (if r.halt.stop ≤ r.halt.stop then some (c.runEstimate β hT r r.halt.stop)
      else none) = some x' := hx
    rw [if_pos le_rfl] at h'
    obtain rfl := Option.some.inj h'
    rw [c.runEstimate_stop β hT pol r out s]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  learn_a := fun s o' => by
    have e : ∀ t : Fin (H + 1), (c.runRecord β hT pol r out ρ η hη).vecAt t o' *
        (c.runRecord β hT pol r out ρ η hη).smoothedAt t s =
        if t.val ≤ r.halt.stop then
          pointStream r.obs t.val o' * c.runEstimate β hT r t.val s else 0 := fun t => by
      rw [runRecord_vecAt, runRecord_smoothedAt]
      split_ifs <;> simp
    simp only [e]
    rw [sum_fin_upTo r.halt.stop_le
      (fun τ => pointStream r.obs τ o' * c.runEstimate β hT r τ s)]
    show |(c.runAfter β hT r ρ η hη).a.conc o' s - _| ≤ 0
    rw [runAfter_a]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  learn_c := fun o' => by
    simp only [runRecord_vecAt]
    rw [sum_fin_upTo r.halt.stop_le (fun τ => pointStream r.obs τ o')]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  learn_d := fun s => by
    rw [runRecord_smoothedAt]
    simp only [Fin.val_zero, Nat.zero_le, if_true]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  learn_e := fun r' hr p => by
    obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη hr
    have e : (c.runStep β hT pol r out
        (c.runRecord β hT pol r out ρ η hη).stop).posterior p =
        (c.trialOf β hT hd).softPosteriorAt (c.trialOf β hT hd).gen.model.A
          (c.trialOf β hT hd).gen.model.A_nonneg (pointStream r.obs) r.halt.stopTemperature
          r.halt.stop (pol p) := by
      rw [Trial.softPosteriorAt_point]
      unfold runStep
      rw [dif_neg (by show ¬ r.halt.stop < r.halt.stop; exact lt_irrefl _)]
      rfl
    rw [e]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  test_iff := fun t => by
    show (if t.val ≤ r.halt.stop then some _ else none : Option ℝ).isSome ↔ t.val ≤ r.halt.stop
    split_ifs with h <;> simp [h]
  test_met := fun hlt v hv => by
    have h' : (if r.halt.stop ≤ r.halt.stop then
      some (f ((c.trialOf β hT hd).softStateEstimateUpTo (c.trialOf β hT hd).gen.model.A
        (c.trialOf β hT hd).gen.model.A_nonneg (pointStream r.obs)
        (r.halt.temperatureAt r.halt.stop) r.halt.stop 0)) else none) = some v := hv
    rw [if_pos le_rfl] at h'
    obtain rfl := Option.some.inj h'
    unfold Trial.Stopped.temperatureAt
    rw [dif_neg (lt_irrefl _)]
    exact r.halt.met hlt
  test_not_before := fun t v ht hv => by
    have ht' : t.val < r.halt.stop := Fin.lt_def.mp ht
    have h' : (if t.val ≤ r.halt.stop then
      some (f ((c.trialOf β hT hd).softStateEstimateUpTo (c.trialOf β hT hd).gen.model.A
        (c.trialOf β hT hd).gen.model.A_nonneg (pointStream r.obs)
        (r.halt.temperatureAt t.val) t.val 0)) else none) = some v := hv
    rw [if_pos ht'.le] at h'
    obtain rfl := Option.some.inj h'
    unfold Trial.Stopped.temperatureAt
    rw [dif_pos ht']
    exact not_le.mp (r.halt.not_before t.val ht')

/-- The run clauses of a hard stopped run.  The hard record stores `said`,
not the soft point vector, so this is the separate hard form. -/
theorem runRecord_runValid (hout : r.halt.Agrees out) (hE : ∃ π, 0 < c.e.weight π) :
    (c.runRecord β hT pol r out ρ η hη).RunValid 0 :=
  (c.runRecord_valid_direct β hT pol r out ρ η hη hout hE).runValid

/-- The count-table clauses for the single-kind hard record. -/
theorem runRecord_countsValid (hout : r.halt.Agrees out) (hE : ∃ π, 0 < c.e.weight π) :
    (c.runRecord β hT pol r out ρ η hη).CountsValid 0 :=
  (c.runRecord_valid_direct β hT pol r out ρ η hη hout hE).countsValid

/-- **A hard run read from counts is valid**, assembled from its run and
single-kind count-table parts. -/
theorem runRecord_valid (hout : r.halt.Agrees out) (hE : ∃ π, 0 < c.e.weight π) :
    (c.runRecord β hT pol r out ρ η hη).Valid 0 :=
  (TrialRecord.valid_iff_runValid_and_countsValid
    (c.runRecord β hT pol r out ρ η hη)).mpr
    ⟨c.runRecord_runValid β hT pol r out ρ η hη hout hE,
      c.runRecord_countsValid β hT pol r out ρ η hη hout hE⟩

end Concentrations

end DarkTower.AIF

#print axioms DarkTower.AIF.Concentrations.runRecord_valid
