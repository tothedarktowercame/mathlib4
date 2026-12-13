import DarkTower.AIF.LevelsKinds

/-!
# A lower run ends on a condition

Diagram queue DQ4 (`futon2 wm-defproject.clj`); design agreed with claude-11
(whistle r23, 2026-12-13). Until here every trial ran for its planned length
`T`. In the literature a lower sequence "terminates when the uncertainty
about states prescribed by higher levels is 1/64 nats or less" (Friston et
al. 2018, Neurosci. Biobehav. Rev. 90); the reference has the test at
`spm_MDP_VB_X.m:1005–1018`, takes no action at the step where it holds
(`:1038`), and learns from the steps run (`:1114–1175`). This module states
that: the planned length is an upper bound, and a run ends at the first step
where a test holds of the estimate it would pass up.

* `Trial.softPosteriorAt`, `softSmoothedMassUpTo`, `softStateEstimateUpTo`,
  `softPairsUpTo`, `softTransitionCountUpTo`, `Concentrations.learnSoftUpTo`:
  the end-of-trial quantities of `TrialLearning`, read at a step `n` from
  what was read up to `n`. At `n = T` and the prior temperature each is the
  existing definition (`…_last`, `learnSoftUpTo_last`).
* `Trial.settledFrom_last_iff`: **precision is settled at the last step
  exactly at the prior temperature.** So one rule covers every step: the
  estimate at a step is averaged by that step's posterior over policies at
  its settled temperature. At the last step that is `softFinalPosterior`.
* `Trial.softStateEstimateUpTo_congr_upTo`: the estimate at `n` reads only
  what was read up to `n` (`Smoothing.fwd_congr_upTo`, `bwd_congr_upTo`).
* `Trial.Stopped`: **a trial read up to the step where it stops**, for any
  test on the estimate of the first state. `Stopped.estimate` is what is
  passed up; `Stopped.test_estimate`: a run that stops before its planned
  length passes up an estimate that meets the test;
  `Stopped.stop_le_of_test`: the length is the first step where the test
  holds; `Stopped.estimate_congr`: nothing after the stop is read.
* `StoppedRun`, `Level.ofStoppingTrial`: a trial with hard observations that
  ends on a condition, as a level. `TrialRun.toStopped`,
  `StoppedRun.toTrialRun`: a run of a trial is a stopped run under a test
  that never holds, with the same estimate and the same learning.
* `StoppedDeepRunOver`, `StoppingUpper`, `Level.stackStopping`: the same for
  a run over a lower level, so that a middle level stops too.
  `DeepRunOver.toStopped`, `StoppedDeepRunOver.toOver`, and
  `Level.stackStopping_toStopped_estimate/_totalSteps/_next`,
  `Level.stack_toOver_estimate/_totalSteps/_next`: **`Level.stack` is the
  case of a test that never holds.**
* `Level.stackStopping_totalSteps_le`, `Level.towerStopping_totalSteps_le`:
  a tower of `n + 1` levels of planned length `T` takes at most
  `(T + 1)^(n + 1)` steps at the bottom;
  `Level.towerStopping_never_totalSteps`: with a test that never holds it
  takes exactly that many (the count of `Level.tower_totalSteps`).
* `entropyAtMost`, `FactorLink.entropyAtMost`: the paper's test, and the
  reference's form of it for several lower factors.

## Declared

* **The posterior that averages the estimate at the stopping step includes
  `G` for the planned steps that will not be run.** The reference forms
  `u(:,t)` and the estimate before it sets `T = t` (`:963`, `:992`,
  `:1017`), and learns the habit from that same `u(:,T)` (`:1174`). Dropping
  `G` after the test would pass up an estimate the test never read.
* **`G` at every step rolls out to the planned length `T`**: the agent plans
  as if the run goes to `T`. Nothing in the literature read plans for the
  stop.
* **A preference that depends on the step counts from the start of the
  trial** (`Turn`: `x.gen.C.shift t`). A preference anchored at the end of
  the run cannot be stated, since the end is not known when planning. Such a
  preference is also not learned from counts here: `Concentrations.c` has one
  column, and the preference read from it is the same at every step. (The
  reference, with a column per step, learns only the columns up to the stop,
  `:1150–1156`.)
* **Transition counts use the posterior over policies at the stopping step
  throughout** (Da Costa et al. 2020 eq. 32, as `TrialLearning`). The
  reference weights each transition by the posterior at that transition's own
  later step (`u(k,t)`, `:1139`), with the beliefs taken at the end.
* **The test is a parameter.** The paper's is `entropyAtMost χ`. At or below
  `χ` follows the paper; the code tests strictly below (`:1017`). `0·ln 0` is
  0 here; the reference's `spm_log` puts a floor under the logarithm. For
  several lower factors the reference sums the entropies of the marginals of
  the linked factors, which is at least the entropy of their joint (not
  proved here), so its test is the stricter one.
* **The threshold belongs to the level**: it is an argument of
  `Level.ofStoppingTrial` and `Level.stackStopping`, not a constant.
* **Only a level with a level above it has the test** (the reference:
  `isfield(MDP,'factor')`). A `Level` is always a level seen from above; the
  top of a model is a `Trial` or a `DeepRunOver` and runs its planned length.
* **At the stopping step the record holds a temperature and no action**
  (`Stopped.stopTemperature`); results of turns exist only for the steps
  before the stop (`Stopped.turn`). The prediction handed down at a step
  reads only earlier turns (`DeepRunOver.predicted_congr_before`), and
  `StoppedDeepRunOver.predicted_eq` is stated for every way of filling in the
  turns not taken. If the upper level has no action at all there is no such
  filling and the clause says nothing.
* **Our `G` at a step counts only the steps after it; the reference's
  includes that step and the surprise about the first state** (`:906–910`,
  `:912`). So in the reference the temperature at the last step is not the
  prior one, and here it is. This is a difference in `G`, declared here for
  DQ9.
* Existence of a stopped run is not proved, as for `TrialRun` and `DeepRun`.
* A stopped run records `obs : ℕ → O` and what was passed up as functions on
  all of `ℕ`; nothing reads them after the stop (`Stopped.estimate_congr`,
  `Concentrations.learnSoftUpTo_congr_upTo`, `learnFromStopped_congr`).
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

universe u

set_option linter.unusedSectionVars false

/-! ## The end-of-trial quantities, read at step `n` -/

namespace Trial

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] {T : ℕ} (x : Trial S O U T)
  {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ)
  (ℓ : ℕ → O → ℝ) (hℓ : ∀ t o, 0 ≤ ℓ t o)

/-- The posterior over policies at step `n`, at temperature `β`, from what
was read up to `n`. -/
noncomputable def softPosteriorAt (β : PolicyTemperature) (n : ℕ) (π : Policy U T) : ℝ :=
  (x.posteriorFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β n π).toReal

theorem softPosteriorAt_nonneg (β : PolicyTemperature) (n : ℕ) (π : Policy U T) :
    0 ≤ x.softPosteriorAt K hK ξ β n π :=
  ENNReal.toReal_nonneg

/-- At the last step and the prior temperature it is the end-of-trial
posterior. -/
theorem softPosteriorAt_last (π : Policy U T) :
    x.softPosteriorAt K hK ξ x.betaPrior T π = x.softFinalPosterior K hK ξ π := rfl

open Classical in
/-- The mass the belief under `π` about step `τ` gives state `s`, once the
outcomes of steps `0 … n` have been read. 0 where `π` has been ruled out. -/
noncomputable def softSmoothedMassUpTo (n : ℕ) (π : Policy U T) (τ : ℕ) (s : S) : ℝ :=
  if Smoothing.evidence (streamLikelihood K ξ) (fun τ' => x.gen.model.B (x.actionAt π τ'))
      x.gen.model.q₀ id (τ + (n - τ)) = 0 then 0
  else Smoothing.smoothed (streamLikelihood K ξ) (fun τ' => x.gen.model.B (x.actionAt π τ'))
      x.gen.model.q₀ id τ (n - τ) s

include hK in
theorem softSmoothedMassUpTo_nonneg (n : ℕ) (π : Policy U T) (τ : ℕ) (s : S) :
    0 ≤ x.softSmoothedMassUpTo K ξ n π τ s := by
  unfold softSmoothedMassUpTo
  split_ifs
  · exact le_rfl
  · exact Smoothing.smoothed_nonneg _ _ _ _ (streamLikelihood_nonneg K hK ξ)
      (fun _ => x.gen.model.B_nonneg _) x.gen.model.q₀_nonneg τ (n - τ) s

theorem softSmoothedMassUpTo_last (π : Policy U T) (τ : ℕ) (s : S) :
    x.softSmoothedMassUpTo K ξ T π τ s = x.softSmoothedMass K ξ π τ s := rfl

/-- **The state estimate about step `τ` at step `n`**: the beliefs under each
policy smoothed over the outcomes read up to `n`, averaged by the posterior
over policies at `n` (the reference's `X(:,τ)` at time `n`,
`spm_MDP_VB_X.m:985–990`). -/
noncomputable def softStateEstimateUpTo (β : PolicyTemperature) (n τ : ℕ) (s : S) : ℝ :=
  ∑ π : Policy U T, x.softPosteriorAt K hK ξ β n π * x.softSmoothedMassUpTo K ξ n π τ s

theorem softStateEstimateUpTo_nonneg (β : PolicyTemperature) (n τ : ℕ) (s : S) :
    0 ≤ x.softStateEstimateUpTo K hK ξ β n τ s :=
  Finset.sum_nonneg fun π _ =>
    mul_nonneg (x.softPosteriorAt_nonneg K hK ξ β n π)
      (x.softSmoothedMassUpTo_nonneg K hK ξ n π τ s)

/-- At the last step and the prior temperature it is the end-of-trial
estimate. -/
theorem softStateEstimateUpTo_last (τ : ℕ) (s : S) :
    x.softStateEstimateUpTo K hK ξ x.betaPrior T τ s = x.softStateEstimate K hK ξ τ s := rfl

/-- One pair (outcome vector scaled by `η`, state estimate at `n`) for each
of the steps `0 … n`. -/
noncomputable def softPairsUpTo (β : PolicyTemperature) (n : ℕ) (η : ℝ) :
    DirichletLearning.Trial O S :=
  List.ofFn fun τ : Fin (n + 1) =>
    ((fun o => η * ℓ τ.val o), x.softStateEstimateUpTo K hK ξ β n τ.val)

include hℓ in
theorem softPairsUpTo_nonneg (β : PolicyTemperature) (n : ℕ) (η : ℝ) (hη : 0 ≤ η) :
    DirichletLearning.TrialNonneg (x.softPairsUpTo K hK ξ ℓ β n η) := by
  intro p hp
  obtain ⟨τ, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨fun o => mul_nonneg hη (hℓ τ.val o), x.softStateEstimateUpTo_nonneg K hK ξ β n τ.val⟩

theorem softPairsUpTo_length (β : PolicyTemperature) (n : ℕ) (η : ℝ) :
    (x.softPairsUpTo K hK ξ ℓ β n η).length = n + 1 := by
  simp [softPairsUpTo]

variable [DecidableEq U]

/-- The count the steps `0 … n` add to the move `s → s'` under action `u`:
the `n` transitions that were made, each policy's pair of beliefs weighted by
the posterior over policies at `n`. -/
noncomputable def softTransitionCountUpTo (β : PolicyTemperature) (n : ℕ) (u : U)
    (s s' : S) : ℝ :=
  ∑ τ ∈ Finset.range n, ∑ π : Policy U T,
    if x.actionAt π τ = u then
      x.softPosteriorAt K hK ξ β n π *
        (x.softSmoothedMassUpTo K ξ n π (τ + 1) s' * x.softSmoothedMassUpTo K ξ n π τ s)
    else 0

theorem softTransitionCountUpTo_nonneg (β : PolicyTemperature) (n : ℕ) (u : U) (s s' : S) :
    0 ≤ x.softTransitionCountUpTo K hK ξ β n u s s' :=
  Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun π _ => by
    split_ifs
    · exact mul_nonneg (x.softPosteriorAt_nonneg K hK ξ β n π)
        (mul_nonneg (x.softSmoothedMassUpTo_nonneg K hK ξ n π (τ + 1) s')
          (x.softSmoothedMassUpTo_nonneg K hK ξ n π τ s))
    · exact le_rfl

theorem softTransitionCountUpTo_last (u : U) (s s' : S) :
    x.softTransitionCountUpTo K hK ξ x.betaPrior T u s s' =
      x.softTransitionCount K hK ξ u s s' := rfl

/-- A run that stops before its first action adds no transition count. -/
theorem softTransitionCountUpTo_zero (β : PolicyTemperature) (u : U) (s s' : S) :
    x.softTransitionCountUpTo K hK ξ β 0 u s s' = 0 := by
  simp [softTransitionCountUpTo]

end Trial

namespace Concentrations

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] {T : ℕ} [Nonempty S] [Nonempty O]
  (c : Concentrations S O U T) (x : Trial S O U T) (η : ℝ) (hη : 0 ≤ η)
  {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ)
  (ℓ : ℕ → O → ℝ) (hℓ : ∀ t o, 0 ≤ ℓ t o)

/-- **Learning from the steps `0 … n` of a trial**, with the posterior over
policies at `n` taken at temperature `β`. As `learnSoft`, with `n` in place
of the planned length: likelihood and preference counts from the `n + 1`
outcomes read, transition counts from the `n` moves made, the first-state
counts from the estimate at `n`, the habit from the posterior at `n`
(`spm_MDP_VB_X.m:1114–1175`, where `T` is by then the step the run stopped
at). -/
noncomputable def learnSoftUpTo (β : PolicyTemperature) (n : ℕ) : Concentrations S O U T where
  a := DirichletLearning.accumulate c.a (x.softPairsUpTo K hK ξ ℓ β n η)
    (x.softPairsUpTo_nonneg K hK ξ ℓ hℓ β n η hη)
  b := fun u s s' => c.b u s s' + η * x.softTransitionCountUpTo K hK ξ β n u s s'
  b_pos := fun u s s' => add_pos_of_pos_of_nonneg (c.b_pos u s s')
    (mul_nonneg hη (x.softTransitionCountUpTo_nonneg K hK ξ β n u s s'))
  c := fun o => c.c o + η * ∑ τ ∈ Finset.range (n + 1), ℓ τ o
  c_pos := fun o => add_pos_of_pos_of_nonneg (c.c_pos o)
    (mul_nonneg hη (Finset.sum_nonneg fun τ _ => hℓ τ o))
  d := initialPriorLearning c.d (x.softStateEstimateUpTo K hK ξ β n 0)
  d_pos := fun s => add_pos_of_pos_of_nonneg (c.d_pos s)
    (x.softStateEstimateUpTo_nonneg K hK ξ β n 0 s)
  e := c.e.accumulate (fun π => η * x.softPosteriorAt K hK ξ β n π)
    (fun π => mul_nonneg hη (x.softPosteriorAt_nonneg K hK ξ β n π))

/-- At the planned length and the prior temperature it is `learnSoft`. -/
theorem learnSoftUpTo_last :
    c.learnSoftUpTo x η hη K hK ξ ℓ hℓ x.betaPrior T = c.learnSoft x η hη K hK ξ ℓ hℓ := rfl

/-- A run that stops before its first action leaves the transition counts as
they were. -/
theorem learnSoftUpTo_zero_b (β : PolicyTemperature) (u : U) (s s' : S) :
    (c.learnSoftUpTo x η hη K hK ξ ℓ hℓ β 0).b u s s' = c.b u s s' := by
  show c.b u s s' + η * x.softTransitionCountUpTo K hK ξ β 0 u s s' = _
  rw [x.softTransitionCountUpTo_zero]; ring

end Concentrations

/-! ## Smoothing reads only the outcomes up to the step -/

namespace Smoothing

variable {S : Type*} [Fintype S] (B : ℕ → S → S → ℝ) (q₀ : S → ℝ)

theorem fwd_congr_upTo {A A' : S → ℕ → ℝ} : ∀ (τ : ℕ), (∀ t ≤ τ, ∀ s, A s t = A' s t) →
    fwd A B q₀ id τ = fwd A' B q₀ id τ
  | 0, h => by
    funext s
    simp only [fwd, id, h 0 le_rfl s]
  | τ + 1, h => by
    funext s'
    simp only [fwd, id]
    rw [fwd_congr_upTo τ fun t ht s => h t (Nat.le_succ_of_le ht) s, h (τ + 1) le_rfl s']

theorem bwd_congr_upTo {A A' : S → ℕ → ℝ} : ∀ (k τ : ℕ),
    (∀ t, τ < t → t ≤ τ + k → ∀ s, A s t = A' s t) → bwd A B id k τ = bwd A' B id k τ
  | 0, _, _ => rfl
  | k + 1, τ, h => by
    funext s
    simp only [bwd, id]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [h (τ + 1) (Nat.lt_succ_self τ) (by omega) s',
      bwd_congr_upTo k (τ + 1) fun t h1 h2 s => h t (by omega) (by omega) s]

theorem evidence_congr_upTo {A A' : S → ℕ → ℝ} (t : ℕ) (h : ∀ τ ≤ t, ∀ s, A s τ = A' s τ) :
    evidence A B q₀ id t = evidence A' B q₀ id t := by
  unfold evidence
  rw [fwd_congr_upTo B q₀ t h]

theorem smoothed_congr_upTo {A A' : S → ℕ → ℝ} (τ k : ℕ)
    (h : ∀ t ≤ τ + k, ∀ s, A s t = A' s t) (s : S) :
    smoothed A B q₀ id τ k s = smoothed A' B q₀ id τ k s := by
  unfold smoothed
  rw [fwd_congr_upTo B q₀ τ fun t ht s => h t (by omega) s,
    bwd_congr_upTo B k τ fun t _ h2 s => h t h2 s, evidence_congr_upTo B q₀ (τ + k) h]

end Smoothing

namespace Trial

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] {T : ℕ} (x : Trial S O U T)
  {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)

theorem softPosteriorAt_congr_upTo (ξ ξ' : ℕ → Ω → ℝ) (β : PolicyTemperature) (n : ℕ)
    (h : ∀ τ ≤ n, ξ τ = ξ' τ) (π : Policy U T) :
    x.softPosteriorAt K hK ξ β n π = x.softPosteriorAt K hK ξ' β n π := by
  have hb : ∀ π, x.softBeliefUnder K hK ξ π n = x.softBeliefUnder K hK ξ' π n :=
    fun π => x.softBeliefUnder_congr_upTo K hK ξ ξ' π n h
  have hF : ∀ π, x.softFreeEnergy K hK ξ π n = x.softFreeEnergy K hK ξ' π n :=
    fun π => x.softFreeEnergy_congr_upTo K hK ξ ξ' π n h
  simp only [softPosteriorAt, Trial.posteriorFrom, Trial.gFrom, hb, hF]

theorem softSmoothedMassUpTo_congr_upTo (ξ ξ' : ℕ → Ω → ℝ) (n : ℕ)
    (h : ∀ τ ≤ n, ξ τ = ξ' τ) (π : Policy U T) (τ : ℕ) (hτ : τ ≤ n) (s : S) :
    x.softSmoothedMassUpTo K ξ n π τ s = x.softSmoothedMassUpTo K ξ' n π τ s := by
  have hl : ∀ t ≤ τ + (n - τ), ∀ s, streamLikelihood K ξ s t = streamLikelihood K ξ' s t :=
    fun t ht s => by unfold streamLikelihood; rw [h t (by omega)]
  unfold softSmoothedMassUpTo
  rw [Smoothing.evidence_congr_upTo _ _ _ hl]
  split_ifs
  · rfl
  · exact Smoothing.smoothed_congr_upTo _ _ τ (n - τ) hl s

/-- **The estimate at step `n` reads only what was read up to `n`.** -/
theorem softStateEstimateUpTo_congr_upTo (ξ ξ' : ℕ → Ω → ℝ) (β : PolicyTemperature) (n : ℕ)
    (h : ∀ τ ≤ n, ξ τ = ξ' τ) (τ : ℕ) (hτ : τ ≤ n) (s : S) :
    x.softStateEstimateUpTo K hK ξ β n τ s = x.softStateEstimateUpTo K hK ξ' β n τ s := by
  unfold softStateEstimateUpTo
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [x.softPosteriorAt_congr_upTo K hK ξ ξ' β n h π,
    x.softSmoothedMassUpTo_congr_upTo K ξ ξ' n h π τ hτ s]

/-! ## One rule for the temperature: at the last step it is the prior one -/

variable (bel : Policy U T → ℕ → Option (Belief S)) (F : Policy U T → ℕ → EReal)

/-- At the last step `G` is 0 or `⊤`, so its real part is 0. -/
theorem gFrom_last_toReal (π : Policy U T) : (x.gFrom bel π T).toReal = 0 := by
  unfold Trial.gFrom
  cases bel π T with
  | none => simp
  | some s => simp

/-- **Precision is settled at the last step exactly at the prior
temperature.** No action remains, `G` contributes nothing, and the precision
equation `β = β_prior + (π − π₀)·G` reads `β = β_prior`. So the end-of-trial
posterior (`softFinalPosterior`) is the posterior at the settled temperature,
as at every other step. -/
theorem settledFrom_last_iff (β : PolicyTemperature) :
    x.SettledFrom bel F β T ↔ β = x.betaPrior := by
  unfold Trial.SettledFrom Trial.precisionErrorFrom
  simp only [x.gFrom_last_toReal bel, mul_zero, Finset.sum_const_zero, add_zero]
  constructor
  · intro h
    cases β with
    | mk b hb =>
      cases hx : x.betaPrior with
      | mk b' hb' =>
        rw [hx] at h
        simp only at h
        have : b = b' := by linarith
        subst this
        rfl
  · intro h
    rw [h]; ring

/-! ## A stopped reading of a trial -/

variable [DecidableEq U] (ξ : ℕ → Ω → ℝ)

/-- **A trial read up to the step where it stops.** The planned length `T`
is an upper bound. `turn t` is the result of turn `t` for each step before
`stop`. At `stop` precision settles (`stopTemperature`) and no action is
taken: the record of that step holds a temperature only. The test is read on
the estimate of the first state as it stands at each step; it fails at every
step before `stop`, and holds at `stop` unless the run reached the planned
length. -/
structure Stopped (test : (S → ℝ) → Prop) where
  stop : ℕ
  stop_le : stop ≤ T
  turn : ∀ t, t < stop → TurnOutput U
  stopTemperature : PolicyTemperature
  yields : ∀ t (h : t < stop), x.SoftYields K hK ξ t (lt_of_lt_of_le h stop_le) (turn t h)
  settled : x.SettledFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) stopTemperature stop
  not_before : ∀ t (h : t < stop),
    ¬ test (x.softStateEstimateUpTo K hK ξ (turn t h).temperature t 0)
  met : stop < T → test (x.softStateEstimateUpTo K hK ξ stopTemperature stop 0)

namespace Stopped

variable {x K hK ξ} {test : (S → ℝ) → Prop} (h : x.Stopped K hK ξ test)

/-- **What a stopped run passes up**: the estimate of its first state at the
step where it stopped. It is the quantity the test read. -/
noncomputable def estimate (s : S) : ℝ :=
  x.softStateEstimateUpTo K hK ξ h.stopTemperature h.stop 0 s

theorem estimate_nonneg (s : S) : 0 ≤ h.estimate s :=
  x.softStateEstimateUpTo_nonneg K hK ξ _ _ 0 s

/-- **When a run stops before its planned length, the estimate it passes up
meets the test.** -/
theorem test_estimate (hlt : h.stop < T) : test h.estimate := h.met hlt

/-- The temperature the run settled at step `t ≤ stop`. -/
def temperatureAt (t : ℕ) : PolicyTemperature :=
  if ht : t < h.stop then (h.turn t ht).temperature else h.stopTemperature

/-- **The run's length is the first step where the test holds**: if the test
holds on the estimate at a step, at that step's settled temperature, the run
has stopped by then. -/
theorem stop_le_of_test (t : ℕ) (ht : test (x.softStateEstimateUpTo K hK ξ (h.temperatureAt t) t 0)) :
    h.stop ≤ t := by
  by_contra hlt
  have hlt' : t < h.stop := Nat.lt_of_not_le hlt
  unfold temperatureAt at ht
  rw [dif_pos hlt'] at ht
  exact h.not_before t hlt' ht

/-- A run that reached the planned length settled at the prior temperature
there. -/
theorem stopTemperature_of_last (hT : h.stop = T) : h.stopTemperature = x.betaPrior := by
  have := h.settled
  rw [hT] at this
  exact (x.settledFrom_last_iff _ _ _).mp this

/-- A turn's result given for every step of the planned length agrees with a
stopped run if it is the run's result at each turn taken. -/
def Agrees (out : Fin T → TurnOutput U) : Prop :=
  ∀ t (ht : t < h.stop), out ⟨t, lt_of_lt_of_le ht h.stop_le⟩ = h.turn t ht

/-- Under a test that never holds, a run goes to its planned length. -/
theorem stop_eq_of_never (h : x.Stopped K hK ξ fun _ => False) : h.stop = T := by
  by_contra hne
  exact h.met (lt_of_le_of_ne h.stop_le hne)

/-- **A stopped run reads nothing after the step where it stopped**: its
estimate is the same for any stream that agrees up to `stop`. -/
theorem estimate_congr (ξ' : ℕ → Ω → ℝ) (hξ : ∀ τ ≤ h.stop, ξ τ = ξ' τ) (s : S) :
    h.estimate s = x.softStateEstimateUpTo K hK ξ' h.stopTemperature h.stop 0 s :=
  x.softStateEstimateUpTo_congr_upTo K hK ξ ξ' _ _ hξ 0 (Nat.zero_le _) s

end Stopped

end Trial

/-! ## Learning reads nothing after the step it learns up to -/

namespace Concentrations

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] {T : ℕ} [Nonempty S] [Nonempty O]
  (c : Concentrations S O U T) (x : Trial S O U T) (η : ℝ) (hη : 0 ≤ η)
  {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)

/-- **Learning from the steps `0 … n` reads nothing after step `n`**: it is
the same for any two streams, and any two records of outcome vectors, that
agree up to `n`. -/
theorem learnSoftUpTo_congr_upTo (ξ ξ' : ℕ → Ω → ℝ) (ℓ ℓ' : ℕ → O → ℝ)
    (hℓ : ∀ t o, 0 ≤ ℓ t o) (hℓ' : ∀ t o, 0 ≤ ℓ' t o) (β : PolicyTemperature) (n : ℕ)
    (hξ : ∀ τ ≤ n, ξ τ = ξ' τ) (hl : ∀ τ ≤ n, ℓ τ = ℓ' τ) :
    c.learnSoftUpTo x η hη K hK ξ ℓ hℓ β n = c.learnSoftUpTo x η hη K hK ξ' ℓ' hℓ' β n := by
  have hpost : x.softPosteriorAt K hK ξ β n = x.softPosteriorAt K hK ξ' β n :=
    funext fun π => x.softPosteriorAt_congr_upTo K hK ξ ξ' β n hξ π
  have hmass : ∀ π τ, τ ≤ n →
      x.softSmoothedMassUpTo K ξ n π τ = x.softSmoothedMassUpTo K ξ' n π τ :=
    fun π τ hτ => funext fun s => x.softSmoothedMassUpTo_congr_upTo K ξ ξ' n hξ π τ hτ s
  have hest : ∀ τ ≤ n,
      x.softStateEstimateUpTo K hK ξ β n τ = x.softStateEstimateUpTo K hK ξ' β n τ :=
    fun τ hτ => funext fun s => x.softStateEstimateUpTo_congr_upTo K hK ξ ξ' β n hξ τ hτ s
  have hpairs : x.softPairsUpTo K hK ξ ℓ β n η = x.softPairsUpTo K hK ξ' ℓ' β n η := by
    unfold Trial.softPairsUpTo
    congr 1
    funext τ
    rw [hest τ.val (Nat.le_of_lt_succ τ.isLt), hl τ.val (Nat.le_of_lt_succ τ.isLt)]
  have htrans : x.softTransitionCountUpTo K hK ξ β n = x.softTransitionCountUpTo K hK ξ' β n := by
    funext u s s'
    unfold Trial.softTransitionCountUpTo
    refine Finset.sum_congr rfl fun τ hτ => Finset.sum_congr rfl fun π _ => ?_
    have hτn : τ < n := Finset.mem_range.mp hτ
    rw [hpost, hmass π (τ + 1) hτn, hmass π τ (Nat.le_of_lt hτn)]
  have hc : (fun o => ∑ τ ∈ Finset.range (n + 1), ℓ τ o) =
      fun o => ∑ τ ∈ Finset.range (n + 1), ℓ' τ o :=
    funext fun o => Finset.sum_congr rfl fun τ hτ => by
      rw [hl τ (Nat.le_of_lt_succ (Finset.mem_range.mp hτ))]
  have hc' : ∀ o, ∑ τ ∈ Finset.range (n + 1), ℓ τ o = ∑ τ ∈ Finset.range (n + 1), ℓ' τ o :=
    fun o => congrFun hc o
  unfold learnSoftUpTo
  simp only [hpairs, htrans, hest 0 (Nat.zero_le n), hpost, hc']

end Concentrations

/-! ## A stopped run of a trial with hard observations -/

section Hard

variable {S O U : Type u} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] {T : ℕ}

/-- **A run of a trial that ends on a condition**: the observations the
world supplied, and the trial read on them up to the step where it stops. -/
structure StoppedRun (x : Trial S O U T) (test : (S → ℝ) → Prop) where
  obs : ℕ → O
  halt : x.Stopped x.gen.model.A x.gen.model.A_nonneg (pointStream obs) test

/-- **A run of a trial is a stopped run under a test that never holds.** -/
def TrialRun.toStopped {x : Trial S O U T} (r : TrialRun x) : StoppedRun x fun _ => False where
  obs := r.obs
  halt :=
    { stop := T
      stop_le := le_rfl
      turn := fun t h => r.out ⟨t, h⟩
      stopTemperature := x.betaPrior
      yields := fun t h => (x.softYields_point r.obs t h _).mpr (r.yields ⟨t, h⟩)
      settled := (x.settledFrom_last_iff _ _ _).mpr rfl
      not_before := fun _ _ hf => hf
      met := fun hlt => absurd hlt (lt_irrefl _) }

/-- And conversely. -/
def StoppedRun.toTrialRun {x : Trial S O U T} (r : StoppedRun x fun _ => False) : TrialRun x where
  obs := r.obs
  out := fun t => r.halt.turn t.val (by rw [r.halt.stop_eq_of_never]; exact t.isLt)
  yields := fun t => (x.softYields_point r.obs t.val t.isLt _).mp
    (r.halt.yields t.val (by rw [r.halt.stop_eq_of_never]; exact t.isLt))

theorem TrialRun.toStopped_estimate {x : Trial S O U T} (r : TrialRun x) :
    r.toStopped.halt.estimate = r.stateEstimate 0 := rfl

theorem StoppedRun.toTrialRun_estimate {x : Trial S O U T} (r : StoppedRun x fun _ => False) :
    r.toTrialRun.stateEstimate 0 = r.halt.estimate := by
  funext s
  unfold Trial.Stopped.estimate
  rw [r.halt.stopTemperature_of_last r.halt.stop_eq_of_never, r.halt.stop_eq_of_never]
  rfl

variable [Nonempty S] [Nonempty O]

/-- Learning from a stopped run: `learnSoftUpTo` on the point masses of the
observations of the steps run. -/
noncomputable def Concentrations.learnFromStopped (c : Concentrations S O U T)
    {x : Trial S O U T} {test : (S → ℝ) → Prop} (η : ℝ) (hη : 0 ≤ η) (r : StoppedRun x test) :
    Concentrations S O U T :=
  c.learnSoftUpTo x η hη x.gen.model.A x.gen.model.A_nonneg (pointStream r.obs)
    (pointStream r.obs) (pointStream_nonneg r.obs) r.halt.stopTemperature r.halt.stop

theorem Concentrations.learnFromStopped_toStopped (c : Concentrations S O U T)
    {x : Trial S O U T} (η : ℝ) (hη : 0 ≤ η) (r : TrialRun x) :
    c.learnFromStopped η hη r.toStopped = c.learnFrom η hη r := rfl

theorem Concentrations.learnFrom_toTrialRun (c : Concentrations S O U T)
    {x : Trial S O U T} (η : ℝ) (hη : 0 ≤ η) (r : StoppedRun x fun _ => False) :
    c.learnFrom η hη r.toTrialRun = c.learnFromStopped η hη r := by
  unfold Concentrations.learnFromStopped
  rw [r.halt.stopTemperature_of_last r.halt.stop_eq_of_never, r.halt.stop_eq_of_never]
  rfl

/-- **Learning from a stopped run does not depend on any observation after
the stop.** -/
theorem Concentrations.learnFromStopped_congr (c : Concentrations S O U T)
    {x : Trial S O U T} {test : (S → ℝ) → Prop} (η : ℝ) (hη : 0 ≤ η) (r : StoppedRun x test)
    (obs' : ℕ → O) (h : ∀ τ ≤ r.halt.stop, r.obs τ = obs' τ) :
    c.learnFromStopped η hη r =
      c.learnSoftUpTo x η hη x.gen.model.A x.gen.model.A_nonneg (pointStream obs')
        (pointStream obs') (pointStream_nonneg obs') r.halt.stopTemperature r.halt.stop :=
  c.learnSoftUpTo_congr_upTo x η hη _ _ _ _ _ _ _ _ _ _
    (fun τ hτ => by unfold pointStream; rw [h τ hτ])
    (fun τ hτ => by unfold pointStream; rw [h τ hτ])

/-- **A trial that ends on a condition is a level.** A run stops at the first
step where the test holds of the estimate it would pass up; it passes up the
estimate at that step, reports the steps it ran, and carries the counts
learned from those steps. -/
noncomputable def Level.ofStoppingTrial (β : PolicyTemperature) (hT : 0 < T) (η : ℝ)
    (hη : 0 ≤ η) (test : (S → ℝ) → Prop) : Level S where
  State := Concentrations S O U T
  prior := fun c => initialBeliefAsBelief (c.trial β hT).gen.model
  Run := fun c h =>
    StoppedRun ((c.trial β hT).withInitial h.first.p h.first.nonneg h.first.sum_one) test
  estimate := fun r => r.halt.estimate
  estimate_nonneg := fun r s => r.halt.estimate_nonneg s
  steps := fun r => r.halt.stop + 1
  totalSteps := fun r => r.halt.stop + 1
  next := fun {c} {_} r => c.learnFromStopped η hη r

/-- A run of a stopping trial takes at most the planned number of steps. -/
theorem Level.ofStoppingTrial_totalSteps_le (β : PolicyTemperature) (hT : 0 < T) (η : ℝ)
    (hη : 0 ≤ η) (test : (S → ℝ) → Prop)
    {c : (Level.ofStoppingTrial (O := O) (U := U) (T := T) β hT η hη test).State}
    {h : HandedDown S}
    (r : (Level.ofStoppingTrial (O := O) (U := U) (T := T) β hT η hη test).Run c h) :
    (Level.ofStoppingTrial (O := O) (U := U) (T := T) β hT η hη test).totalSteps r ≤ T + 1 :=
  Nat.succ_le_succ r.halt.stop_le

/-- **A run that took fewer steps than planned passes up an estimate that
meets the test.** -/
theorem Level.ofStoppingTrial_test (β : PolicyTemperature) (hT : 0 < T) (η : ℝ)
    (hη : 0 ≤ η) (test : (S → ℝ) → Prop)
    {c : (Level.ofStoppingTrial (O := O) (U := U) (T := T) β hT η hη test).State}
    {h : HandedDown S}
    (r : (Level.ofStoppingTrial (O := O) (U := U) (T := T) β hT η hη test).Run c h)
    (hlt : (Level.ofStoppingTrial (O := O) (U := U) (T := T) β hT η hη test).steps r < T + 1) :
    test ((Level.ofStoppingTrial (O := O) (U := U) (T := T) β hT η hη test).estimate r) :=
  r.halt.test_estimate (Nat.lt_of_succ_lt_succ hlt)

end Hard

/-! ## A stopped run over a lower level -/

section Deep

variable {S₂ O₂ U₂ S₁ Ω : Type u} {T₂ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
  [Fintype S₁] [Fintype Ω]

/-- **A run of an upper trial over a lower level that ends on a condition.**
As `DeepRunOver`, with the upper trial read up to the step where it stops
(`halt`): the lower level is run once at each upper step `t ≤ stop`, and not
after. The prediction for a step `t ≤ stop` reads the results of the turns
before `t` only, so it is stated for every way of filling in results for the
turns that were not taken (`Stopped.Agrees`). -/
structure StoppedDeepRunOver (lower : Level S₁) (J : Join O₂ S₁ S₂ Ω) (x₂ : Trial S₂ O₂ U₂ T₂)
    (c₁ : lower.State) (test : (S₂ → ℝ) → Prop) where
  /-- What the lower level passed up at each upper step. -/
  passedState : ℕ → S₁ → ℝ
  /-- The upper trial read up to the step where it stops. -/
  halt : x₂.Stopped (J.kernel x₂.gen.model.A) (J.kernel_nonneg _ x₂.gen.model.A_nonneg)
    (fun τ => J.up (passedState τ)) test
  /-- The upper level's predicted outcome at each step. -/
  predicted : ℕ → O₂ → ℝ
  predicted_nonneg : ∀ t o, 0 ≤ predicted t o
  predicted_sum : ∀ t, ∑ o, predicted t o = 1
  predicted_eq : ∀ t, t ≤ halt.stop → ∀ out : Fin T₂ → TurnOutput U₂, halt.Agrees out → ∀ o,
    predicted t o = x₂.predictedOutcomeAt (J.kernel x₂.gen.model.A)
      (J.kernel_nonneg _ x₂.gen.model.A_nonneg) (fun τ => J.up (passedState τ)) out t o
  /-- The lower level's carried state at each upper step. -/
  lowerState : ℕ → lower.State
  lowerState_zero : lowerState 0 = c₁
  /-- The lower level's run at each upper step up to the stop. -/
  run : ∀ t, t ≤ halt.stop →
    lower.Run (lowerState t)
      (J.hand (predicted t) (predicted_nonneg t) (predicted_sum t) (lower.prior (lowerState t)))
  ascended : ∀ t (ht : t ≤ halt.stop), passedState t = lower.estimate (run t ht)
  carried : ∀ t (ht : t ≤ halt.stop), lowerState (t + 1) = lower.next (run t ht)

variable {lower : Level S₁} {J : Join O₂ S₁ S₂ Ω} {x₂ : Trial S₂ O₂ U₂ T₂} {c₁ : lower.State}

/-- **A run over a lower level is a stopped run under a test that never
holds.** -/
def DeepRunOver.toStopped (R : DeepRunOver lower J x₂ c₁) :
    StoppedDeepRunOver lower J x₂ c₁ fun _ => False where
  passedState := R.passedState
  halt :=
    { stop := T₂
      stop_le := le_rfl
      turn := fun t h => R.out ⟨t, h⟩
      stopTemperature := x₂.betaPrior
      yields := fun t h => R.yields ⟨t, h⟩
      settled := (x₂.settledFrom_last_iff _ _ _).mpr rfl
      not_before := fun _ _ hf => hf
      met := fun hlt => absurd hlt (lt_irrefl _) }
  predicted := R.predicted
  predicted_nonneg := R.predicted_nonneg
  predicted_sum := R.predicted_sum
  predicted_eq := fun t ht out hout o => by
    have : out = R.out := funext fun τ => hout τ.val τ.isLt
    rw [this]
    exact R.predicted_eq t ht o
  lowerState := R.lowerState
  lowerState_zero := R.lowerState_zero
  run := fun t ht => R.run ⟨t, Nat.lt_succ_of_le ht⟩
  ascended := fun t ht => R.ascended ⟨t, Nat.lt_succ_of_le ht⟩
  carried := fun t ht => R.carried ⟨t, Nat.lt_succ_of_le ht⟩

/-- And conversely. -/
def StoppedDeepRunOver.toOver (R : StoppedDeepRunOver lower J x₂ c₁ fun _ => False) :
    DeepRunOver lower J x₂ c₁ where
  passedState := R.passedState
  out := fun t => R.halt.turn t.val (by rw [R.halt.stop_eq_of_never]; exact t.isLt)
  yields := fun t => R.halt.yields t.val (by rw [R.halt.stop_eq_of_never]; exact t.isLt)
  predicted := R.predicted
  predicted_nonneg := R.predicted_nonneg
  predicted_sum := R.predicted_sum
  predicted_eq := fun t ht o =>
    R.predicted_eq t (by rw [R.halt.stop_eq_of_never]; exact ht) _ (fun _ _ => rfl) o
  lowerState := R.lowerState
  lowerState_zero := R.lowerState_zero
  run := fun t => R.run t.val (by rw [R.halt.stop_eq_of_never]; exact Nat.le_of_lt_succ t.isLt)
  ascended := fun t =>
    R.ascended t.val (by rw [R.halt.stop_eq_of_never]; exact Nat.le_of_lt_succ t.isLt)
  carried := fun t =>
    R.carried t.val (by rw [R.halt.stop_eq_of_never]; exact Nat.le_of_lt_succ t.isLt)

/-- What was passed up at the steps run, and nothing after them. -/
def StoppedDeepRunOver.passedTo {test : (S₂ → ℝ) → Prop}
    (R : StoppedDeepRunOver lower J x₂ c₁ test) (t : ℕ) (s : S₁) : ℝ :=
  if t < R.halt.stop + 1 then R.passedState t s else 0

theorem StoppedDeepRunOver.passedTo_nonneg {test : (S₂ → ℝ) → Prop}
    (R : StoppedDeepRunOver lower J x₂ c₁ test) (t : ℕ) (s : S₁) : 0 ≤ R.passedTo t s := by
  unfold StoppedDeepRunOver.passedTo
  split_ifs with h
  · rw [R.ascended t (Nat.le_of_lt_succ h)]
    exact lower.estimate_nonneg _ s
  · exact le_rfl

/-- **A stopped run over a lower level uses no value passed up after it
stopped**: what it passes up is the same for any record of what was passed
that agrees up to the stop. -/
theorem StoppedDeepRunOver.estimate_congr {test : (S₂ → ℝ) → Prop}
    (R : StoppedDeepRunOver lower J x₂ c₁ test) (passed' : ℕ → S₁ → ℝ)
    (h : ∀ τ ≤ R.halt.stop, R.passedState τ = passed' τ) (s : S₂) :
    R.halt.estimate s = x₂.softStateEstimateUpTo (J.kernel x₂.gen.model.A)
      (J.kernel_nonneg _ x₂.gen.model.A_nonneg) (fun τ => J.up (passed' τ))
      R.halt.stopTemperature R.halt.stop 0 s :=
  R.halt.estimate_congr _ (fun τ hτ => by simp only [h τ hτ]) s

/-- **What the upper level of a pair supplies when runs end on a
condition**: as `Upper`, with learning from the steps run, at the temperature
settled at the stop. -/
structure StoppingUpper (S₂ O₂ U₂ S₁ Ω : Type u) (T₂ : ℕ) [Fintype S₂] [DecidableEq S₂]
    [Fintype O₂] [DecidableEq O₂] [Fintype S₁] where
  State : Type u
  trial : State → Trial S₂ O₂ U₂ T₂
  join : Join O₂ S₁ S₂ Ω
  learn : State → HandedDown S₂ → PolicyTemperature → ℕ → (X : ℕ → S₁ → ℝ) →
    (∀ t s, 0 ≤ X t s) → State

/-- The upper trial of a pair, started from the belief handed down to it. -/
def StoppingUpper.trialFrom (V : StoppingUpper S₂ O₂ U₂ S₁ Ω T₂) (c : V.State)
    (h : HandedDown S₂) : Trial S₂ O₂ U₂ T₂ :=
  (V.trial c).withInitial h.first.p h.first.nonneg h.first.sum_one

/-- Learning from the whole planned length at the prior temperature gives an
`Upper`. -/
def StoppingUpper.toUpper (V : StoppingUpper S₂ O₂ U₂ S₁ Ω T₂) : Upper S₂ O₂ U₂ S₁ Ω T₂ where
  State := V.State
  trial := V.trial
  join := V.join
  learn := fun c h X hX => V.learn c h (V.trial c).betaPrior T₂ X hX

theorem StoppingUpper.learn_congr (V : StoppingUpper S₂ O₂ U₂ S₁ Ω T₂) (c : V.State)
    (h : HandedDown S₂) {β β' : PolicyTemperature} {n n' : ℕ} {X X' : ℕ → S₁ → ℝ}
    (hX : ∀ t s, 0 ≤ X t s) (hX' : ∀ t s, 0 ≤ X' t s) (hβ : β = β') (hn : n = n')
    (hXX : X = X') : V.learn c h β n X hX = V.learn c h β' n' X' hX' := by
  subst hβ hn hXX
  rfl

/-- **Two levels joined, with a stopping test on the upper one, are a
level.** A run is a stopped run of the upper trial over the lower level. It
passes up the upper trial's estimate of its own first state at the step where
it stopped, reports the upper steps run, and the sum of the bottom-level
steps of the lower runs made. -/
noncomputable def Level.stackStopping (lower : Level S₁) (V : StoppingUpper S₂ O₂ U₂ S₁ Ω T₂)
    (test : (S₂ → ℝ) → Prop) : Level S₂ where
  State := V.State × lower.State
  prior := fun c => initialBeliefAsBelief (V.trial c.1).gen.model
  Run := fun c h => StoppedDeepRunOver lower V.join (V.trialFrom c.1 h) c.2 test
  estimate := fun R => R.halt.estimate
  estimate_nonneg := fun R s => R.halt.estimate_nonneg s
  steps := fun R => R.halt.stop + 1
  totalSteps := fun R =>
    ∑ t : Fin (R.halt.stop + 1), lower.totalSteps (R.run t.val (Nat.le_of_lt_succ t.isLt))
  next := fun {c} {h} R =>
    (V.learn c.1 h R.halt.stopTemperature R.halt.stop R.passedTo R.passedTo_nonneg,
      R.lowerState (R.halt.stop + 1))

variable (V : StoppingUpper S₂ O₂ U₂ S₁ Ω T₂) {c : V.State} {h : HandedDown S₂}

/-- **A run that took fewer upper steps than planned passes up an estimate
that meets the test.** -/
theorem StoppedDeepRunOver.test_estimate {test : (S₂ → ℝ) → Prop}
    (R : StoppedDeepRunOver lower J x₂ c₁ test) (hlt : R.halt.stop < T₂) :
    test R.halt.estimate := R.halt.test_estimate hlt

/-! ### `Level.stack` is the case of a test that never holds -/

theorem Level.stackStopping_toStopped_estimate
    (R : DeepRunOver lower V.join (V.trialFrom c h) c₁) :
    (lower.stackStopping V fun _ => False).estimate (c := (c, c₁)) (h := h) R.toStopped =
      (lower.stack V.toUpper).estimate (c := (c, c₁)) (h := h) R := rfl

theorem Level.stackStopping_toStopped_totalSteps
    (R : DeepRunOver lower V.join (V.trialFrom c h) c₁) :
    (lower.stackStopping V fun _ => False).totalSteps (c := (c, c₁)) (h := h) R.toStopped =
      (lower.stack V.toUpper).totalSteps (c := (c, c₁)) (h := h) R := rfl

theorem Level.stackStopping_toStopped_next
    (R : DeepRunOver lower V.join (V.trialFrom c h) c₁) :
    (lower.stackStopping V fun _ => False).next (c := (c, c₁)) (h := h) R.toStopped =
      (lower.stack V.toUpper).next (c := (c, c₁)) (h := h) R := rfl

theorem Level.stack_toOver_estimate
    (R : StoppedDeepRunOver lower V.join (V.trialFrom c h) c₁ fun _ => False) :
    (lower.stack V.toUpper).estimate (c := (c, c₁)) (h := h) R.toOver =
      (lower.stackStopping V fun _ => False).estimate (c := (c, c₁)) (h := h) R := by
  funext s
  show _ = R.halt.estimate s
  unfold Trial.Stopped.estimate
  rw [R.halt.stopTemperature_of_last R.halt.stop_eq_of_never, R.halt.stop_eq_of_never]
  rfl

theorem Level.stack_toOver_totalSteps
    (R : StoppedDeepRunOver lower V.join (V.trialFrom c h) c₁ fun _ => False) :
    (lower.stack V.toUpper).totalSteps (c := (c, c₁)) (h := h) R.toOver =
      (lower.stackStopping V fun _ => False).totalSteps (c := (c, c₁)) (h := h) R := by
  show ∑ t : Fin (T₂ + 1), lower.totalSteps (R.toOver.run t) =
    ∑ t : Fin (R.halt.stop + 1), lower.totalSteps (R.run t.val (Nat.le_of_lt_succ t.isLt))
  exact Fintype.sum_equiv (finCongr (by rw [R.halt.stop_eq_of_never])) _ _ fun _ => rfl

theorem Level.stack_toOver_next
    (R : StoppedDeepRunOver lower V.join (V.trialFrom c h) c₁ fun _ => False) :
    (lower.stack V.toUpper).next (c := (c, c₁)) (h := h) R.toOver =
      (lower.stackStopping V fun _ => False).next (c := (c, c₁)) (h := h) R := by
  have hstop := R.halt.stop_eq_of_never
  have hX : R.toOver.passedTo = R.passedTo := by
    funext t s
    unfold DeepRunOver.passedTo StoppedDeepRunOver.passedTo
    rw [hstop]
    rfl
  show (V.learn c h (V.trial c).betaPrior T₂ R.toOver.passedTo R.toOver.passedTo_nonneg,
      R.lowerState (T₂ + 1)) =
    (V.learn c h R.halt.stopTemperature R.halt.stop R.passedTo R.passedTo_nonneg,
      R.lowerState (R.halt.stop + 1))
  refine Prod.ext ?_ ?_
  · exact V.learn_congr c h R.toOver.passedTo_nonneg R.passedTo_nonneg
      (R.halt.stopTemperature_of_last hstop).symm hstop.symm hX
  · show R.lowerState (T₂ + 1) = R.lowerState (R.halt.stop + 1)
    rw [hstop]

/-! ### Bounds on the steps taken -/

/-- **If no run of the lower level takes more than `N` bottom-level steps, no
run of the pair takes more than `(T₂ + 1)·N`**, whatever the test. -/
theorem Level.stackStopping_totalSteps_le (test : (S₂ → ℝ) → Prop) (N : ℕ)
    (hN : ∀ {c' : lower.State} {h' : HandedDown S₁} (r : lower.Run c' h'),
      lower.totalSteps r ≤ N)
    {c : (lower.stackStopping V test).State} {h : HandedDown S₂}
    (R : (lower.stackStopping V test).Run c h) :
    (lower.stackStopping V test).totalSteps R ≤ (T₂ + 1) * N := by
  show ∑ t : Fin (R.halt.stop + 1),
    lower.totalSteps (R.run t.val (Nat.le_of_lt_succ t.isLt)) ≤ _
  calc ∑ t : Fin (R.halt.stop + 1), lower.totalSteps (R.run t.val (Nat.le_of_lt_succ t.isLt))
      ≤ ∑ _t : Fin (R.halt.stop + 1), N := Finset.sum_le_sum fun t _ => hN _
    _ = (R.halt.stop + 1) * N := by simp
    _ ≤ (T₂ + 1) * N := Nat.mul_le_mul_right N (Nat.succ_le_succ R.halt.stop_le)

/-- The upper steps of a stopped pair are at most the planned number. -/
theorem Level.stackStopping_steps_le (test : (S₂ → ℝ) → Prop)
    {c : (lower.stackStopping V test).State} {h : HandedDown S₂}
    (R : (lower.stackStopping V test).Run c h) :
    (lower.stackStopping V test).steps R ≤ T₂ + 1 :=
  Nat.succ_le_succ R.halt.stop_le

/-- **Counts with the one-kind link are an upper level whose runs may stop.**
Its learning is `Upper.ofCounts`'s, from the steps run. -/
noncomputable def StoppingUpper.ofCounts [Nonempty S₂] [Nonempty O₂] [DecidableEq S₁]
    (L : Link O₂ S₁) (β : PolicyTemperature) (hT : 0 < T₂) (η : ℝ) (hη : 0 ≤ η) :
    StoppingUpper S₂ O₂ U₂ S₁ S₁ T₂ where
  State := Concentrations S₂ O₂ U₂ T₂
  trial := fun c => c.trial β hT
  join := L.join
  learn := fun c h βn n X hX =>
    c.learnSoftUpTo ((c.trial β hT).withInitial h.first.p h.first.nonneg h.first.sum_one) η hη
      (L.kernel ((c.trial β hT).withInitial h.first.p h.first.nonneg
        h.first.sum_one).gen.model.A)
      (L.kernel_nonneg _ ((c.trial β hT).withInitial h.first.p h.first.nonneg
        h.first.sum_one).gen.model.A_nonneg)
      X (fun t => L.ascend (X t)) (fun t o => L.ascend_nonneg _ (hX t) o) βn n

/-- With learning from the whole planned length it is `Upper.ofCounts`. -/
theorem StoppingUpper.ofCounts_toUpper [Nonempty S₂] [Nonempty O₂] [DecidableEq S₁]
    (L : Link O₂ S₁) (β : PolicyTemperature) (hT : 0 < T₂) (η : ℝ) (hη : 0 ≤ η) :
    (StoppingUpper.ofCounts (S₂ := S₂) (U₂ := U₂) L β hT η hη).toUpper =
      Upper.ofCounts (S₂ := S₂) (U₂ := U₂) L β hT η hη := rfl

end Deep

/-! ## Any depth: the planned lengths bound the steps -/

section Tower

variable {S O U : Type u} {T : ℕ} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] [Nonempty S] [Nonempty O]
  (L : Link O S) (β : PolicyTemperature) (hT : 0 < T) (η : ℝ) (hη : 0 ≤ η)
  (test : (S → ℝ) → Prop)

/-- **A tower of `n + 1` levels whose runs end on a condition**: as
`Level.tower`, each level with the test. (The top level of a model has no
level above it and no test; this is the tower seen from above, as every
`Level` is.) -/
noncomputable def Level.towerStopping : ℕ → Level S
  | 0 => Level.ofStoppingTrial (O := O) (U := U) (T := T) β hT η hη test
  | n + 1 => (Level.towerStopping n).stackStopping
      (StoppingUpper.ofCounts (U₂ := U) (T₂ := T) L β hT η hη) test

/-- **A run of `n + 1` levels of planned length `T` takes at most
`(T + 1)^(n + 1)` steps at the bottom.** -/
theorem Level.towerStopping_totalSteps_le :
    ∀ (n : ℕ) {c : (Level.towerStopping (U := U) L β hT η hη test n).State}
    {h : HandedDown S} (r : (Level.towerStopping (U := U) L β hT η hη test n).Run c h),
    (Level.towerStopping (U := U) L β hT η hη test n).totalSteps r ≤ (T + 1) ^ (n + 1)
  | 0, _, _, r => by
    rw [pow_one]
    exact Level.ofStoppingTrial_totalSteps_le β hT η hη test r
  | n + 1, _, _, r => by
    have := Level.stackStopping_totalSteps_le
      (lower := Level.towerStopping (U := U) L β hT η hη test n)
      (StoppingUpper.ofCounts (U₂ := U) (T₂ := T) L β hT η hη) test ((T + 1) ^ (n + 1))
      (fun r' => Level.towerStopping_totalSteps_le n r') r
    calc _ ≤ (T + 1) * (T + 1) ^ (n + 1) := this
      _ = (T + 1) ^ (n + 1 + 1) := by ring

/-- **Under a test that never holds the bound is met**: the count of
`Level.tower_totalSteps`. -/
theorem Level.towerStopping_never_totalSteps :
    ∀ (n : ℕ) {c : (Level.towerStopping (U := U) L β hT η hη (fun _ => False) n).State}
    {h : HandedDown S}
    (r : (Level.towerStopping (U := U) L β hT η hη (fun _ => False) n).Run c h),
    (Level.towerStopping (U := U) L β hT η hη (fun _ => False) n).totalSteps r =
      (T + 1) ^ (n + 1)
  | 0, c, h, r => by
    show r.halt.stop + 1 = _
    rw [r.halt.stop_eq_of_never, pow_one]
  | n + 1, c, h, r => by
    show ∑ t : Fin (r.halt.stop + 1),
      (Level.towerStopping (U := U) L β hT η hη (fun _ => False) n).totalSteps
        (r.run t.val (Nat.le_of_lt_succ t.isLt)) = _
    rw [Finset.sum_congr rfl fun t _ => Level.towerStopping_never_totalSteps n (r.run t.val _)]
    simp [r.halt.stop_eq_of_never, pow_succ, mul_comm]

end Tower

/-! ## The paper's test: residual uncertainty at or below a threshold -/

section Entropy

/-- The entropy of a mass, in nats, with `0·ln 0 = 0`. -/
noncomputable def entropy {S : Type*} [Fintype S] (p : S → ℝ) : ℝ := ∑ s, Real.negMulLog (p s)

/-- **The paper's stopping test**: the entropy of the estimate is at or below
the threshold `χ` (Friston et al. 2018: a sequence "terminates when the
uncertainty about states prescribed by higher levels is 1/64 nats or less";
the reference's `chi`, `spm_MDP_VB_X.m:229`, `:1017`). -/
def entropyAtMost {S : Type*} [Fintype S] (χ : ℝ) : (S → ℝ) → Prop := fun p => entropy p ≤ χ

theorem entropy_nonneg {S : Type*} [Fintype S] (p : S → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hsum : ∑ s, p s = 1) : 0 ≤ entropy p :=
  Finset.sum_nonneg fun s _ => Real.negMulLog_nonneg (hp s)
    (hsum ▸ Finset.single_le_sum (fun s _ => hp s) (Finset.mem_univ s))

/-- A certain estimate has entropy 0, so it meets the test at any threshold
that is not negative. -/
theorem entropy_point {S : Type*} [Fintype S] [DecidableEq S] (a : S) :
    entropy (fun s => if s = a then (1 : ℝ) else 0) = 0 :=
  Finset.sum_eq_zero fun s _ => by
    show Real.negMulLog (if s = a then 1 else 0) = 0
    split_ifs <;> simp

variable {M : Type*} {O₂ : M → Type*} {N : Type*} [Fintype N] [DecidableEq N]
  {Sf : N → Type*} [∀ f, Fintype (Sf f)] [∀ f, DecidableEq (Sf f)]

/-- **The test for several lower factors**: the sum, over the factors linked
from above, of the entropy of the estimate's marginal in that factor, is at
or below `χ` (the reference: `H(m,f)` for `f` in `MDP.factor`, summed,
`spm_MDP_VB_X.m:1008–1017`; `MDP.factor` holds exactly the linked factors,
`:578–585`). It is not the entropy of the joint over the linked factors. -/
def FactorLink.entropyAtMost (L : FactorLink O₂ Sf) (χ : ℝ) : ((∀ f, Sf f) → ℝ) → Prop :=
  fun X => ∑ f, (if (L.link f).isSome then entropy (marginal X f) else 0) ≤ χ

/-- The test reads the estimate only through its marginals in the linked
factors. -/
theorem FactorLink.entropyAtMost_congr (L : FactorLink O₂ Sf) (χ : ℝ)
    (X X' : (∀ f, Sf f) → ℝ) (h : ∀ f, (L.link f).isSome → marginal X f = marginal X' f) :
    L.entropyAtMost χ X ↔ L.entropyAtMost χ X' := by
  unfold FactorLink.entropyAtMost
  have : ∀ f, (if (L.link f).isSome then entropy (marginal X f) else 0) =
      (if (L.link f).isSome then entropy (marginal X' f) else 0) := fun f => by
    split_ifs with hf
    · rw [h f hf]
    · rfl
  simp only [this]

end Entropy

end DarkTower.AIF
