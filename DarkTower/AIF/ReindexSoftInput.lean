import DarkTower.AIF.SoftTrialRecordOfRun

/-!
# Renaming the soft input of a trial

Soft perception reads a kernel and vector stream only through the soft
likelihood at each state and step.  This module proves that equal soft
likelihoods give equal beliefs, free energies, posteriors, smoothing
statistics, stopping decisions and liveness.  It transports a stopped run
with the same stop, stop temperature and turn outputs.

An equivalence of finite input types supplies the likelihood equality by
reindexing the finite product.  This is the form used to number a dependent
sum of outcome kinds by `Fin`.

## Declared

* `Rcv.soft` stores its kernel and vector themselves.  Those record fields
  are renamed by the caller; this module proves equality of the quantities
  computed from them and does not build a record.
* No statement about hard observation streams is made.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision

variable {S O U Ω Ω' : Type*} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype Ω] [Fintype Ω'] {T : ℕ}

/-- Composing a kernel and vector with an equivalence leaves their soft
likelihood unchanged. -/
theorem softLikelihood_equiv (e : Ω' ≃ Ω) (K : S → Ω → ℝ)
    (ξ : Ω → ℝ) (s : S) :
    softLikelihood (fun s o => K s (e o)) (fun o => ξ (e o)) s =
      softLikelihood K ξ s := by
  unfold softLikelihood
  exact Equiv.prod_comp e (fun o : Ω => K s o ^ ξ o)

/-- The pointwise likelihood hypothesis for streams obtained by composing
both the kernel and vectors with an equivalence. -/
theorem softLikelihood_stream_equiv (e : Ω' ≃ Ω) (K : S → Ω → ℝ)
    (ξ : ℕ → Ω → ℝ) :
    ∀ t s, softLikelihood (fun s o => K s (e o)) (fun o => ξ t (e o)) s =
      softLikelihood K (ξ t) s :=
  fun t s => softLikelihood_equiv e K (ξ t) s

namespace Trial

variable (x : Trial S O U T)
  (K : S → Ω → ℝ) (hK : ∀ s o, 0 ≤ K s o) (ξ : ℕ → Ω → ℝ)
  (K' : S → Ω' → ℝ) (hK' : ∀ s o, 0 ≤ K' s o) (ξ' : ℕ → Ω' → ℝ)
  (hL : ∀ t s, softLikelihood K' (ξ' t) s = softLikelihood K (ξ t) s)

include hL

theorem softBeliefUnder_input_eq (π : Policy U T) (t : ℕ) :
    x.softBeliefUnder K' hK' ξ' π t = x.softBeliefUnder K hK ξ π t := by
  induction t with
  | zero =>
    unfold softBeliefUnder
    exact softBayes_congr K' hK' K hK
      (B := noTransition) (hB := noTransition_nonneg)
      (ξ := ξ' 0) (ξ' := ξ 0) (s := initialBeliefAsBelief x.gen.model) (hL 0)
  | succ t ih =>
    simp only [softBeliefUnder, ih]
    apply Option.bind_congr
    intro b hb
    exact softBayes_congr K' hK' K hK
      (B := x.gen.model.B (x.actionAt π t)) (hB := x.gen.model.B_nonneg _)
      (ξ := ξ' (t + 1)) (ξ' := ξ (t + 1)) (s := b) (hL (t + 1))

theorem softStepFreeEnergy_input_eq (π : Policy U T) (t : ℕ) :
    x.softStepFreeEnergy K' hK' ξ' π t = x.softStepFreeEnergy K hK ξ π t := by
  cases t with
  | zero =>
    simp only [softStepFreeEnergy]
    rw [x.softBeliefUnder_input_eq K hK ξ K' hK' ξ' hL]
    have hl : (fun z => softLikelihood K' (ξ' 0) z) =
        fun z => softLikelihood K (ξ 0) z := funext (hL 0)
    rw [hl]
  | succ t =>
    simp only [softStepFreeEnergy]
    rw [x.softBeliefUnder_input_eq K hK ξ K' hK' ξ' hL,
      x.softBeliefUnder_input_eq K hK ξ K' hK' ξ' hL]
    have hl : (fun z => softLikelihood K' (ξ' (t + 1)) z) =
        fun z => softLikelihood K (ξ (t + 1)) z := funext (hL (t + 1))
    rw [hl]

theorem softFreeEnergy_input_eq (π : Policy U T) (t : ℕ) :
    x.softFreeEnergy K' hK' ξ' π t = x.softFreeEnergy K hK ξ π t := by
  induction t with
  | zero => exact x.softStepFreeEnergy_input_eq K hK ξ K' hK' ξ' hL π 0
  | succ t ih =>
    rw [softFreeEnergy, softFreeEnergy, ih,
      x.softStepFreeEnergy_input_eq K hK ξ K' hK' ξ' hL]

variable [Fintype U] [DecidableEq U]

theorem softPosteriorAt_input_eq (β : PolicyTemperature) (n : ℕ) (π : Policy U T) :
    x.softPosteriorAt K' hK' ξ' β n π = x.softPosteriorAt K hK ξ β n π := by
  unfold softPosteriorAt
  congr 2
  · funext p t; exact x.softBeliefUnder_input_eq K hK ξ K' hK' ξ' hL p t
  · funext p t; exact x.softFreeEnergy_input_eq K hK ξ K' hK' ξ' hL p t

theorem streamLikelihood_input_eq (s : S) (t : ℕ) :
    streamLikelihood K' ξ' s t = streamLikelihood K ξ s t := hL t s

theorem softSmoothedMassUpTo_input_eq (n : ℕ) (π : Policy U T) (τ : ℕ) (s : S) :
    x.softSmoothedMassUpTo K' ξ' n π τ s = x.softSmoothedMassUpTo K ξ n π τ s := by
  unfold softSmoothedMassUpTo
  have hs : streamLikelihood K' ξ' = streamLikelihood K ξ := by
    funext s t; exact hL t s
  rw [hs]

theorem softStateEstimateUpTo_input_eq (β : PolicyTemperature) (n τ : ℕ) (s : S) :
    x.softStateEstimateUpTo K' hK' ξ' β n τ s =
      x.softStateEstimateUpTo K hK ξ β n τ s := by
  unfold softStateEstimateUpTo
  apply Finset.sum_congr rfl
  intro π hπ
  rw [x.softPosteriorAt_input_eq K hK ξ K' hK' ξ' hL,
    x.softSmoothedMassUpTo_input_eq K ξ K' ξ' hL]

theorem softTransitionCountUpTo_input_eq (β : PolicyTemperature) (n : ℕ)
    (u : U) (s s' : S) :
    x.softTransitionCountUpTo K' hK' ξ' β n u s s' =
      x.softTransitionCountUpTo K hK ξ β n u s s' := by
  unfold softTransitionCountUpTo
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro π hπ
  split_ifs
  · rw [x.softPosteriorAt_input_eq K hK ξ K' hK' ξ' hL,
      x.softSmoothedMassUpTo_input_eq K ξ K' ξ' hL,
      x.softSmoothedMassUpTo_input_eq K ξ K' ξ' hL]
  · rfl

theorem settledFrom_input_eq (β : PolicyTemperature) (t : ℕ) :
    x.SettledFrom (x.softBeliefUnder K' hK' ξ') (x.softFreeEnergy K' hK' ξ') β t ↔
      x.SettledFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t := by
  have hb : x.softBeliefUnder K' hK' ξ' = x.softBeliefUnder K hK ξ := by
    funext p n; exact x.softBeliefUnder_input_eq K hK ξ K' hK' ξ' hL p n
  have hf : x.softFreeEnergy K' hK' ξ' = x.softFreeEnergy K hK ξ := by
    funext p n; exact x.softFreeEnergy_input_eq K hK ξ K' hK' ξ' hL p n
  rw [hb, hf]

theorem selectsFrom_input_eq (β : PolicyTemperature) (t : ℕ) (ht : t < T) (u : U) :
    x.SelectsFrom (x.softBeliefUnder K' hK' ξ') (x.softFreeEnergy K' hK' ξ') β t ht u ↔
      x.SelectsFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ) β t ht u := by
  have hb : x.softBeliefUnder K' hK' ξ' = x.softBeliefUnder K hK ξ := by
    funext p n; exact x.softBeliefUnder_input_eq K hK ξ K' hK' ξ' hL p n
  have hf : x.softFreeEnergy K' hK' ξ' = x.softFreeEnergy K hK ξ := by
    funext p n; exact x.softFreeEnergy_input_eq K hK ξ K' hK' ξ' hL p n
  rw [hb, hf]

theorem softYields_input_eq (t : ℕ) (ht : t < T) (r : TurnOutput U) :
    x.SoftYields K' hK' ξ' t ht r ↔ x.SoftYields K hK ξ t ht r := by
  unfold SoftYields YieldsFrom
  rw [x.settledFrom_input_eq K hK ξ K' hK' ξ' hL,
    x.selectsFrom_input_eq K hK ξ K' hK' ξ' hL]

/-- Transport a stopped run between soft inputs with the same likelihoods. -/
def Stopped.reindexInput {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) : x.Stopped K' hK' ξ' test where
  stop := h.stop
  stop_le := h.stop_le
  turn := h.turn
  stopTemperature := h.stopTemperature
  yields t ht := (x.softYields_input_eq K hK ξ K' hK' ξ' hL _ _ _).mpr (h.yields t ht)
  settled := (x.settledFrom_input_eq K hK ξ K' hK' ξ' hL _ _).mpr h.settled
  not_before t ht := by
    have he : x.softStateEstimateUpTo K' hK' ξ' (h.turn t ht).temperature t 0 =
        x.softStateEstimateUpTo K hK ξ (h.turn t ht).temperature t 0 := by
      funext s; exact x.softStateEstimateUpTo_input_eq K hK ξ K' hK' ξ' hL _ _ _ s
    rw [he]; exact h.not_before t ht
  met hlt := by
    have he : x.softStateEstimateUpTo K' hK' ξ' h.stopTemperature h.stop 0 =
        x.softStateEstimateUpTo K hK ξ h.stopTemperature h.stop 0 := by
      funext s; exact x.softStateEstimateUpTo_input_eq K hK ξ K' hK' ξ' hL _ _ _ s
    rw [he]; exact h.met hlt

@[simp] theorem Stopped.reindexInput_stop {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) :
    (Stopped.reindexInput x K hK ξ K' hK' ξ' hL h).stop = h.stop := rfl

@[simp] theorem Stopped.reindexInput_stopTemperature {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) :
    (Stopped.reindexInput x K hK ξ K' hK' ξ' hL h).stopTemperature = h.stopTemperature := rfl

theorem Stopped.reindexInput_agrees {test : (S → ℝ) → Prop}
    (h : x.Stopped K hK ξ test) (out : Fin T → TurnOutput U) :
    (Stopped.reindexInput x K hK ξ K' hK' ξ' hL h).Agrees out ↔ h.Agrees out := Iff.rfl

end Trial

namespace Trial

variable {nS nO nU nP nΩ nΩ' H : ℕ} [NeZero nS] [NeZero nO]
  (x : Trial (Fin nS) (Fin nO) (Fin nU) H)
  (pol : Fin nP ≃ Policy (Fin nU) H)
  (K : Fin nS → Fin nΩ → ℝ) (hK : ∀ s o, 0 ≤ K s o) (ξ : ℕ → Fin nΩ → ℝ)
  (K' : Fin nS → Fin nΩ' → ℝ) (hK' : ∀ s o, 0 ≤ K' s o) (ξ' : ℕ → Fin nΩ' → ℝ)
  (hL : ∀ t s, softLikelihood K' (ξ' t) s = softLikelihood K (ξ t) s)
  {f : (Fin nS → ℝ) → ℝ} {χ : ℝ}
  (h : x.Stopped K hK ξ fun p => f p ≤ χ)

/-- Liveness is unchanged by a soft-input transport. -/
theorem runLive_reindexInput :
    x.RunLive pol K' hK' ξ'
        (Stopped.reindexInput x K hK ξ K' hK' ξ' hL h) ↔
      x.RunLive pol K hK ξ h := by
  unfold RunLive
  constructor <;> intro hl t ht
  · obtain ⟨p, hp, hb⟩ := hl t ht
    refine ⟨p, hp, ?_⟩
    rwa [x.softBeliefUnder_input_eq K hK ξ K' hK' ξ' hL] at hb
  · obtain ⟨p, hp, hb⟩ := hl t ht
    refine ⟨p, hp, ?_⟩
    rwa [x.softBeliefUnder_input_eq K hK ξ K' hK' ξ' hL]

end Trial

end DarkTower.AIF
