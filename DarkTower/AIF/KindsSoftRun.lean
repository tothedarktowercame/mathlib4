import DarkTower.AIF.KindConcentrations
import DarkTower.AIF.PrecisionLearning

/-!
# Kinds read as one stopped soft run

A kinds trial can be read through the disjoint union of its outcome kinds.
The kernel is the tempered likelihood row of the tagged kind, and a soft
vector is the collection of the per-kind received vectors.  Its likelihood
is the product of the per-kind soft likelihoods; point vectors therefore
recover exactly the whole-observation likelihood of `KindConcentrations.trialζ`.

This module also states carried precision for a stopped soft run.  The rate
uses the run's stop, its state estimate at the settled stop temperature, the
per-kind vectors, and their received mask.  `MaskedVectors` states once that
an unreceived kind has the zero vector; the same object is accepted by the
precision relation and by `learnStoppedMasked`.

A soft run to its planned length is represented by a `Trial.Stopped` whose
stop is the planned length (with its turns, settling, and earlier failed tests;
the final test obligation is then vacuous).  Thus `IsStoppedPrecisionKind`
covers the planned-length soft case.  What remains unbridged is a stream of
observed outcomes in a hard `TrialRun` against point vectors in a soft run.

## Declared

* No equality with `KindCounts.IsTrialPrecisionKind` on a hard `TrialRun` is
  claimed.  It needs the hard-run/soft-point-run bridge deliberately omitted
  by `ReindexObservations`.
* This module constructs no record and gives no worked instance.
-/

namespace DarkTower.AIF

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision
open Modalities

universe u

variable {S M U : Type*} {O : M → Type u} [Fintype S] [DecidableEq S]
  [Fintype M] [DecidableEq M] [∀ m, Fintype (O m)] [∀ m, DecidableEq (O m)]
  [∀ m, Nonempty (O m)] {T : ℕ}

namespace KindConcentrations

variable (c : KindConcentrations S O U T)

/-- The tagged-union kernel: a tagged outcome is read through its kind's
tempered likelihood row. -/
noncomputable def unionKernel (ζ : M → S → ℝ) : S → (Σ m, O m) → ℝ :=
  fun s o => (c.kinds.likelihood.temper ζ).A o.1 s o.2

theorem unionKernel_nonneg (ζ : M → S → ℝ) (s : S) (o : Σ m, O m) :
    0 ≤ c.unionKernel ζ s o :=
  (c.kinds.likelihood.temper ζ).A_nonneg o.1 s o.2

/-- Put the vector for each kind beside the others in the tagged union. -/
def unionVector (v : ∀ m, O m → ℝ) : (Σ m, O m) → ℝ :=
  fun o => v o.1 o.2

/-- A soft likelihood on the union is the product of the kinds' soft
likelihoods. -/
theorem softLikelihood_union (ζ : M → S → ℝ) (v : ∀ m, O m → ℝ) (s : S) :
    softLikelihood (c.unionKernel ζ) (unionVector v) s =
      ∏ m, softLikelihood (fun s o => c.unionKernel ζ s ⟨m, o⟩) (v m) s := by
  simp only [softLikelihood, unionVector]
  exact Fintype.prod_sigma _

/-- A zero vector contributes the multiplicative identity for its kind. -/
theorem softLikelihood_kind_zero (ζ : M → S → ℝ) (m : M) (s : S) :
    softLikelihood (fun s o => c.unionKernel ζ s ⟨m, o⟩) (fun _ => 0) s = 1 := by
  simp [softLikelihood]

/-- Point vectors for every kind recover the precise whole-observation
likelihood, including each kind's tempering normalisation. -/
theorem softLikelihood_union_point (ζ : M → S → ℝ) (o : ∀ m, O m) (s : S) :
    softLikelihood (c.unionKernel ζ)
        (unionVector (fun m a => if a = o m then 1 else 0)) s =
      (c.kinds.likelihood.temper ζ).joint s o := by
  rw [c.softLikelihood_union]
  unfold softLikelihood Modal.joint prodMass unionKernel
  apply Finset.prod_congr rfl
  intro m hm
  simp

/-- Point vectors over the union are exactly the likelihood table used by
the kinds trial. -/
theorem softLikelihood_union_point_trial
    {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] [Nonempty S]
    (ζ : M → S → ℝ) (F : ForwardModel S O₀ U) (β : PolicyTemperature)
    (hT : 0 < T) (o : ∀ m, O m) (s : S) :
    softLikelihood (c.unionKernel ζ)
        (unionVector (fun m a => if a = o m then 1 else 0)) s =
      (c.trialζ ζ F β hT).gen.model.A s o := by
  exact c.softLikelihood_union_point ζ o s

/-- Received vectors and their mask.  An unreceived kind has the zero
vector; nonnegativity is the hypothesis needed by learning. -/
structure MaskedVectors (v : ℕ → ∀ m, O m → ℝ) (rcv : ℕ → M → Bool) : Prop where
  nonneg : ∀ t m o, 0 ≤ v t m o
  zero_of_not_received : ∀ t m, rcv t m = false → v t m = 0

section StoppedPrecision

variable [Fintype U] [DecidableEq U]
  {O₀ : Type*} [Fintype O₀] [DecidableEq O₀] [Nonempty S]
  (σ : PrecisionSettings M) (rate₀ : M → ℝ)
  (F : ForwardModel S O₀ U) (β : PolicyTemperature) (hT : 0 < T)
  (v : ℕ → ∀ m, O m → ℝ) (rcv : ℕ → M → Bool)
  {test : (S → ℝ) → Prop}
  (h : (c.trialζ (σ.priorPrecision rate₀) F β hT).Stopped
    (c.unionKernel (σ.priorPrecision rate₀))
    (c.unionKernel_nonneg (σ.priorPrecision rate₀))
    (fun t => unionVector (v t)) test)

/-- The state estimates used by stopped precision: all steps are read at
the settled stop temperature from observations through the union kernel. -/
noncomputable def stoppedStateEstimate : ℕ → S → ℝ :=
  (c.trialζ (σ.priorPrecision rate₀) F β hT).softStateEstimateUpTo
    (c.unionKernel (σ.priorPrecision rate₀))
    (c.unionKernel_nonneg (σ.priorPrecision rate₀))
    (fun t => unionVector (v t)) h.stopTemperature h.stop

/-- A precision per kind settled on a stopped soft run and its received
mask. -/
structure IsStoppedPrecisionKind (z : M → ℝ) : Prop where
  masked : MaskedVectors v rcv
  muted : ∀ m, σ.muted m = true → z m = 0
  settled : ∀ m, σ.muted m = false → z m = 1 / max σ.floor
    (c.kinds.likelihood.precisionRateKind (fun m _ => z m) rcv rate₀ h.stop v
      (c.stoppedStateEstimate σ rate₀ F β hT v h) m)

/-- Every masked stopped run has a floored settled precision per kind. -/
theorem exists_isStoppedPrecisionKind (hv : MaskedVectors v rcv) :
    ∃ z : M → ℝ, (∀ m, σ.muted m = false → 0 < z m ∧ z m ≤ 1 / σ.floor) ∧
      c.IsStoppedPrecisionKind σ rate₀ F β hT v rcv h z := by
  obtain ⟨z, hpos, hset⟩ := c.kinds.likelihood.exists_kindSettled σ.floor_pos rcv rate₀
    h.stop v (c.stoppedStateEstimate σ rate₀ F β hT v h)
  refine ⟨fun m => if σ.muted m = true then 0 else z m, ?_, ?_⟩
  · intro m hm
    simp only [hm, Bool.false_eq_true, if_false]
    exact hpos m
  · refine ⟨hv, fun m hm => by simp [hm], ?_⟩
    intro m hm
    rw [c.kinds.likelihood.precisionRateKind_eq
      (fun m => if σ.muted m = true then 0 else z m)]
    simp only [hm, Bool.false_eq_true, if_false]
    rw [← c.kinds.likelihood.precisionRateKind_eq z]
    exact hset m

/-- The next carried rate after the stopped run. -/
noncomputable def nextRateStopped (z : M → ℝ) : M → ℝ :=
  σ.carriedRate rate₀ fun m =>
    c.kinds.likelihood.precisionRateKind (fun m _ => z m) rcv rate₀ h.stop v
      (c.stoppedStateEstimate σ rate₀ F β hT v h) m

/-- With no forgetting, the next trial starts at the precision inferred by
this stopped run. -/
theorem priorPrecision_nextRateStopped (h1 : σ.omega = 1) (z : M → ℝ)
    (hz : c.IsStoppedPrecisionKind σ rate₀ F β hT v rcv h z)
    {m : M} (hm : σ.muted m = false) (s : S) :
    σ.priorPrecision (c.nextRateStopped σ rate₀ F β hT v rcv h z) m s = z m :=
  σ.priorPrecision_carried h1 rate₀ _ z hm (hz.settled m hm) s

/-- Learning from the stopped run with exactly the vectors whose mask was
used by precision. -/
noncomputable def learnStoppedMasked (hv : MaskedVectors v rcv)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) : KindConcentrations S O U T :=
  c.learnStopped (σ.priorPrecision rate₀) F β hT
    (c.unionKernel (σ.priorPrecision rate₀))
    (c.unionKernel_nonneg (σ.priorPrecision rate₀))
    (fun t => unionVector (v t)) h ρ η hη v hv.nonneg

end StoppedPrecision

end KindConcentrations

end DarkTower.AIF
