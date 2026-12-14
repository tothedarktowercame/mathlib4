import DarkTower.AIF.Stopping

/-!
# Renaming a trial's observations

An equivalence of finite observation types only changes their names.  This
module defines that renaming for forward models, preferences, generative
models and trials.  It proves that rollouts, all three contributions to `G`,
soft perception, policy posteriors, temperatures and the state and transition
statistics read from a soft run are unchanged.  A stopped soft run therefore
transports with the same stopping step, temperature and turn outputs.

Declared:
* hard observation streams and `TrialRun` are not transported here;
* records are not transported here; their soft construction can use the
  stopped-run transport proved below.
-/

namespace DarkTower.AIF

set_option maxHeartbeats 800000

open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon

variable {S O O' U : Type*} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype O'] [DecidableEq O']

/-- A forward model with equivalent names for its observations. -/
def reindexForwardModel (e : O' ≃ O) (M : ForwardModel S O U) :
    ForwardModel S O' U where
  B := M.B
  B_nonneg := M.B_nonneg
  B_rowsum := M.B_rowsum
  A s o := M.A s (e o)
  A_nonneg s o := M.A_nonneg s (e o)
  A_colsum s := by simpa only [Equiv.sum_comp e] using M.A_colsum s
  q₀ := M.q₀
  q₀_nonneg := M.q₀_nonneg
  q₀_sum := M.q₀_sum

/-- A preference with equivalent names for its observations. -/
def Preference.reindex (e : O' ≃ O) (C : Preference O) : Preference O' where
  mass t o := C.mass t (e o)
  nonneg t o := C.nonneg t (e o)

/-- A generative model with equivalent names for its observations. -/
def GenerativeModel.reindexObs {T : ℕ} (e : O' ≃ O) (g : GenerativeModel S O U T) :
    GenerativeModel S O' U T where
  model := reindexForwardModel e g.model
  C := g.C.reindex e
  E := g.E

/-- The same trial with observations named through `e`. -/
def Trial.reindexObs {T : ℕ} (e : O' ≃ O) (x : Trial S O U T) : Trial S O' U T where
  gen := x.gen.reindexObs e
  betaPrior := x.betaPrior
  horizon_pos := x.horizon_pos
  novelty o s := x.novelty (e o) s
  novelty_nonneg o s := x.novelty_nonneg (e o) s

theorem reindexObs_rolloutState (e : O' ≃ O) (M : ForwardModel S O U)
    (σ : ℕ → U) (n : ℕ) : rolloutState (reindexForwardModel e M) σ n = rolloutState M σ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun s' => ∑ s, M.B (σ n) s s' * rolloutState (reindexForwardModel e M) σ n s) =
      fun s' => ∑ s, M.B (σ n) s s' * rolloutState M σ n s
    rw [ih]

theorem reindexObs_predictedOutcome (e : O' ≃ O) (M : ForwardModel S O U)
    (σ : ℕ → U) (n : ℕ) (o : O') :
    predictedOutcome (reindexForwardModel e M) σ n o = predictedOutcome M σ n (e o) := by
  unfold predictedOutcome
  rw [reindexObs_rolloutState]
  rfl

@[simp] theorem planningModel_reindexObs (e : O' ≃ O) (M : ForwardModel S O U)
    (s : Belief S) : planningModel (reindexForwardModel e M) s =
      reindexForwardModel e (planningModel M s) := rfl

namespace Trial

variable {T : ℕ} (e : O' ≃ O) (x : Trial S O U T)

@[simp] theorem reindexObs_actionAt (π : Policy U T) (t : ℕ) :
    (x.reindexObs e).actionAt π t = x.actionAt π t := rfl

theorem reindexObs_noveltyStep (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) :
    (x.reindexObs e).noveltyStep (reindexForwardModel e M) σ n = x.noveltyStep M σ n := by
  unfold noveltyStep
  rw [reindexObs_rolloutState]
  simp only [Trial.reindexObs, GenerativeModel.reindexObs, reindexForwardModel]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  rw [← Equiv.sum_comp e]

theorem reindexObs_noveltyFrom (s : Belief S) (π : Policy U T) (t : ℕ) (ht : t < T) :
    (x.reindexObs e).noveltyFrom s π t ht = x.noveltyFrom s π t ht := by
  unfold noveltyFrom
  apply Finset.sum_congr rfl
  intro i hi
  change (x.reindexObs e).noveltyStep
      (reindexForwardModel e (planningModel x.gen.model s)) _ _ = _
  exact reindexObs_noveltyStep e x _ _ _

theorem reindexObs_rowEntropy (M : ForwardModel S O U) (s : S) :
    rowEntropy (reindexForwardModel e M) s = rowEntropy M s := by
  unfold rowEntropy reindexForwardModel
  rw [← Equiv.sum_comp e]

theorem reindexObs_stepAmbiguity (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ) :
    stepAmbiguity (reindexForwardModel e M) σ n = stepAmbiguity M σ n := by
  simp [stepAmbiguity, reindexObs_rolloutState, reindexObs_rowEntropy]

theorem reindexObs_stepRisk (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ)
    (C : O → ℝ) :
    stepRisk (reindexForwardModel e M) σ n (C ∘ e) = stepRisk M σ n C := by
  unfold stepRisk
  simp only [reindexObs_predictedOutcome]
  have hex : (∃ o : O', 0 < predictedOutcome M σ n (e o) ∧ (C ∘ e) o = 0) ↔
      ∃ o : O, 0 < predictedOutcome M σ n o ∧ C o = 0 := by
    constructor
    · rintro ⟨o, ho, hz⟩; exact ⟨e o, ho, hz⟩
    · rintro ⟨o, ho, hz⟩; exact ⟨e.symm o, by simpa, by simpa⟩
  rw [if_congr hex rfl]
  congr 1
  rw [← Equiv.sum_comp e]
  simp [Function.comp_apply]

theorem reindexObs_stepTerm (M : ForwardModel S O U) (σ : ℕ → U) (n : ℕ)
    (C : ℕ → O → ℝ) :
    stepTerm (reindexForwardModel e M) σ n (fun t => C t ∘ e) = stepTerm M σ n C := by
  simp [stepTerm, reindexObs_stepRisk, reindexObs_stepAmbiguity]

theorem reindexObs_expectedFreeEnergy (M : ForwardModel S O U) {N : ℕ} (hN : 0 < N)
    (π : Fin N → U) (C : Preference O) :
    DarkTower.AIF.expectedFreeEnergy (reindexForwardModel e M) hN π (C.reindex e) =
      DarkTower.AIF.expectedFreeEnergy M hN π C := by
  unfold DarkTower.AIF.expectedFreeEnergy horizonEFE Preference.reindex
  apply Finset.sum_congr rfl
  intro i hi
  exact reindexObs_stepTerm e _ _ _ _

variable {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
  (ξ : ℕ → Ω → ℝ)

theorem reindexObs_softBeliefUnder (π : Policy U T) (t : ℕ) :
    (x.reindexObs e).softBeliefUnder K hK ξ π t = x.softBeliefUnder K hK ξ π t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [softBeliefUnder, softBeliefUnder, ih]
    rfl

theorem reindexObs_softStepFreeEnergy (π : Policy U T) (t : ℕ) :
    (x.reindexObs e).softStepFreeEnergy K hK ξ π t =
      x.softStepFreeEnergy K hK ξ π t := by
  cases t with
  | zero =>
    unfold softStepFreeEnergy
    rw [reindexObs_softBeliefUnder]
    rfl
  | succ t =>
    simp only [softStepFreeEnergy]
    rw [reindexObs_softBeliefUnder e x K hK ξ π t,
      reindexObs_softBeliefUnder e x K hK ξ π (t + 1)]
    simp [Trial.reindexObs, GenerativeModel.reindexObs, reindexForwardModel, actionAt]

theorem reindexObs_softFreeEnergy (π : Policy U T) (t : ℕ) :
    (x.reindexObs e).softFreeEnergy K hK ξ π t = x.softFreeEnergy K hK ξ π t := by
  induction t with
  | zero => exact reindexObs_softStepFreeEnergy e x K hK ξ π 0
  | succ t ih =>
    rw [softFreeEnergy, softFreeEnergy, ih]
    rw [reindexObs_softStepFreeEnergy]

theorem reindexObs_gFrom (bel : Policy U T → ℕ → Option (Belief S))
    (π : Policy U T) (t : ℕ) : (x.reindexObs e).gFrom bel π t = x.gFrom bel π t := by
  unfold gFrom
  split <;> rename_i h
  · split
    · rename_i ht
      change DarkTower.AIF.expectedFreeEnergy
          (reindexForwardModel e (planningModel x.gen.model _)) _ _ ((x.gen.C.shift t).reindex e) -
        ↑((x.reindexObs e).noveltyFrom _ π t ht) = _
      rw [reindexObs_expectedFreeEnergy, reindexObs_noveltyFrom]
    · rfl
  · rfl

variable [Fintype U] [DecidableEq U]

theorem reindexObs_posteriorFrom (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (β : DarkTower.WarMachine.PolicyPrecision.PolicyTemperature) (t : ℕ) (π : Policy U T) :
    (x.reindexObs e).posteriorFrom bel F β t π = x.posteriorFrom bel F β t π := by
  unfold posteriorFrom
  rw [show (x.reindexObs e).gen.E = x.gen.E by rfl]
  congr 1
  funext p
  exact reindexObs_gFrom e x bel p t

theorem reindexObs_priorFrom (bel : Policy U T → ℕ → Option (Belief S))
    (β : DarkTower.WarMachine.PolicyPrecision.PolicyTemperature) (t : ℕ) (π : Policy U T) :
    (x.reindexObs e).priorFrom bel β t π = x.priorFrom bel β t π := by
  unfold priorFrom
  rw [show (x.reindexObs e).gen.E = x.gen.E by rfl]
  congr 1
  funext p
  exact reindexObs_gFrom e x bel p t

theorem reindexObs_softPosteriorAt (β : DarkTower.WarMachine.PolicyPrecision.PolicyTemperature) (n : ℕ) (π : Policy U T) :
    (x.reindexObs e).softPosteriorAt K hK ξ β n π = x.softPosteriorAt K hK ξ β n π := by
  unfold softPosteriorAt
  have hb : (x.reindexObs e).softBeliefUnder K hK ξ = x.softBeliefUnder K hK ξ := by
    funext p t; exact reindexObs_softBeliefUnder e x K hK ξ p t
  have hf : (x.reindexObs e).softFreeEnergy K hK ξ = x.softFreeEnergy K hK ξ := by
    funext p t; exact reindexObs_softFreeEnergy e x K hK ξ p t
  rw [hb, hf, reindexObs_posteriorFrom]

theorem reindexObs_softSmoothedMassUpTo (n : ℕ) (π : Policy U T) (τ : ℕ) (s : S) :
    (x.reindexObs e).softSmoothedMassUpTo K ξ n π τ s =
      x.softSmoothedMassUpTo K ξ n π τ s := by
  unfold softSmoothedMassUpTo
  rfl

theorem reindexObs_softStateEstimateUpTo (β : DarkTower.WarMachine.PolicyPrecision.PolicyTemperature) (n τ : ℕ) (s : S) :
    (x.reindexObs e).softStateEstimateUpTo K hK ξ β n τ s =
      x.softStateEstimateUpTo K hK ξ β n τ s := by
  unfold softStateEstimateUpTo
  apply Finset.sum_congr rfl
  intro π hπ
  rw [reindexObs_softPosteriorAt, reindexObs_softSmoothedMassUpTo]

theorem reindexObs_softTransitionCountUpTo (β : DarkTower.WarMachine.PolicyPrecision.PolicyTemperature) (n : ℕ)
    (u : U) (s s' : S) :
    (x.reindexObs e).softTransitionCountUpTo K hK ξ β n u s s' =
      x.softTransitionCountUpTo K hK ξ β n u s s' := by
  unfold softTransitionCountUpTo
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro π hπ
  rw [reindexObs_actionAt]
  split_ifs
  · rw [reindexObs_softPosteriorAt, reindexObs_softSmoothedMassUpTo,
      reindexObs_softSmoothedMassUpTo]
  · rfl

theorem reindexObs_settledFrom (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (β : DarkTower.WarMachine.PolicyPrecision.PolicyTemperature) (t : ℕ) :
    (x.reindexObs e).SettledFrom bel F β t ↔ x.SettledFrom bel F β t := by
  unfold SettledFrom
  have hp : (x.reindexObs e).precisionErrorFrom bel F β t =
      x.precisionErrorFrom bel F β t := by
    unfold precisionErrorFrom
    rw [show (x.reindexObs e).betaPrior = x.betaPrior by rfl]
    congr 1
    apply Finset.sum_congr rfl
    intro π hπ
    rw [reindexObs_posteriorFrom, reindexObs_priorFrom, reindexObs_gFrom]
  rw [hp]

theorem reindexObs_selectsFrom (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal)
    (β : DarkTower.WarMachine.PolicyPrecision.PolicyTemperature) (t : ℕ) (ht : t < T) (u : U) :
    (x.reindexObs e).SelectsFrom bel F β t ht u ↔ x.SelectsFrom bel F β t ht u := by
  unfold SelectsFrom actionMassFrom
  have hp : ∀ p, (x.reindexObs e).posteriorFrom bel F β t p =
      x.posteriorFrom bel F β t p := reindexObs_posteriorFrom e x bel F β t
  simp only [hp]

theorem reindexObs_yieldsFrom (bel : Policy U T → ℕ → Option (Belief S))
    (F : Policy U T → ℕ → EReal) (t : ℕ) (ht : t < T) (r : TurnOutput U) :
    (x.reindexObs e).YieldsFrom bel F t ht r ↔ x.YieldsFrom bel F t ht r := by
  unfold YieldsFrom
  rw [reindexObs_settledFrom, reindexObs_selectsFrom]

/-- Transport a stopped soft run through an observation renaming.  Its data
fields are definitionally the same: only the trial used to justify them has
changed. -/
def Stopped.reindexObs {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) : (x.reindexObs e).Stopped K hK ξ test where
  stop := h.stop
  stop_le := h.stop_le
  turn := h.turn
  stopTemperature := h.stopTemperature
  yields t ht := by
    have hy := h.yields t ht
    unfold SoftYields at hy ⊢
    have hb : (x.reindexObs e).softBeliefUnder K hK ξ = x.softBeliefUnder K hK ξ := by
      funext p n; exact reindexObs_softBeliefUnder e x K hK ξ p n
    have hf : (x.reindexObs e).softFreeEnergy K hK ξ = x.softFreeEnergy K hK ξ := by
      funext p n; exact reindexObs_softFreeEnergy e x K hK ξ p n
    rw [hb, hf, reindexObs_yieldsFrom]
    exact hy
  settled := by
    have hb : (x.reindexObs e).softBeliefUnder K hK ξ = x.softBeliefUnder K hK ξ := by
      funext p n; exact reindexObs_softBeliefUnder e x K hK ξ p n
    have hf : (x.reindexObs e).softFreeEnergy K hK ξ = x.softFreeEnergy K hK ξ := by
      funext p n; exact reindexObs_softFreeEnergy e x K hK ξ p n
    rw [hb, hf, reindexObs_settledFrom]
    exact h.settled
  not_before t ht := by
    have he : (x.reindexObs e).softStateEstimateUpTo K hK ξ
        (h.turn t ht).temperature t 0 =
        x.softStateEstimateUpTo K hK ξ (h.turn t ht).temperature t 0 := by
      funext s; exact reindexObs_softStateEstimateUpTo e x K hK ξ _ _ _ s
    rw [he]
    exact h.not_before t ht
  met hlt := by
    have he : (x.reindexObs e).softStateEstimateUpTo K hK ξ
        h.stopTemperature h.stop 0 =
        x.softStateEstimateUpTo K hK ξ h.stopTemperature h.stop 0 := by
      funext s; exact reindexObs_softStateEstimateUpTo e x K hK ξ _ _ _ s
    rw [he]
    exact h.met hlt

@[simp] theorem Stopped.reindexObs_stop {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) : (h.reindexObs e).stop = h.stop := rfl

@[simp] theorem Stopped.reindexObs_stopTemperature {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) :
    (h.reindexObs e).stopTemperature = h.stopTemperature := rfl

theorem Stopped.reindexObs_agrees {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) (out : Fin T → TurnOutput U) :
    (h.reindexObs e).Agrees out ↔ h.Agrees out := Iff.rfl

end Trial

end DarkTower.AIF
