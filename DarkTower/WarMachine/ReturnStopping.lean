import DarkTower.AIF.Stopping
import DarkTower.AIF.PrecisionExists

/-!
# Runs stopped by a test or an enacted return

Friston et al. 2018 stop a deep-temporal run when the uncertainty test is met
(`holes/labs/wm-contract/refs/friston2018deep.pdf.txt:318-324`).  The additional
return cause here is the War Machine's rule, fixed by Joe on 2026-12-23: an
enacted operator return ends the run immediately and does not wait for an
answer.
-/

namespace DarkTower.AIF

open PolicyPrecision

universe u

namespace Trial

variable {S O U : Type u} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] {T : ℕ} (x : Trial S O U T)
  {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
  (ξ : ℕ → Ω → ℝ)

/-- A trial read until its uncertainty test holds or its preceding action is
an operator return.  `no_turn_after_return` makes the latter the first and
last return action read by this run. -/
structure ReturnStopped (test : (S → ℝ) → Prop) (isReturn : U → Prop) where
  stop : ℕ
  stop_le : stop ≤ T
  turn : ∀ t, t < stop → TurnOutput U
  stopTemperature : PolicyTemperature
  yields : ∀ t (h : t < stop), x.SoftYields K hK ξ t (lt_of_lt_of_le h stop_le) (turn t h)
  settled : x.SettledFrom (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ)
    stopTemperature stop
  not_before : ∀ t (h : t < stop),
    ¬ test (x.softStateEstimateUpTo K hK ξ (turn t h).temperature t 0)
  ended : stop < T → test (x.softStateEstimateUpTo K hK ξ stopTemperature stop 0) ∨
    ∃ t, ∃ h : t < stop, t + 1 = stop ∧ isReturn (turn t h).action
  no_turn_after_return : ∀ t (h : t < stop), isReturn (turn t h).action → t + 1 = stop

namespace ReturnStopped

variable {x K hK ξ} {test : (S → ℝ) → Prop} {isReturn : U → Prop}

noncomputable def estimate (h : x.ReturnStopped K hK ξ test isReturn) (s : S) : ℝ :=
  x.softStateEstimateUpTo K hK ξ h.stopTemperature h.stop 0 s

def Returned (h : x.ReturnStopped K hK ξ test isReturn) : Prop :=
  ∃ t, ∃ ht : t < h.stop, t + 1 = h.stop ∧ isReturn (h.turn t ht).action

theorem returned_last (h : x.ReturnStopped K hK ξ test isReturn)
    {t : ℕ} (ht : t < h.stop) (hr : isReturn (h.turn t ht).action) :
    t + 1 = h.stop := h.no_turn_after_return t ht hr

/-- An ordinary test-stopped run with no return action is a return-aware run. -/
def ofStopped (h : x.Stopped K hK ξ test)
    (hnone : ∀ t (ht : t < h.stop), ¬ isReturn (h.turn t ht).action) :
    x.ReturnStopped K hK ξ test isReturn where
  stop := h.stop
  stop_le := h.stop_le
  turn := h.turn
  stopTemperature := h.stopTemperature
  yields := h.yields
  settled := h.settled
  not_before := h.not_before
  ended := fun hlt => Or.inl (h.met hlt)
  no_turn_after_return := fun t ht hr => (hnone t ht hr).elim

/-- With an impossible return predicate, return-aware and ordinary stopping
have the same data and stopping obligation. -/
def toStoppedFalse (h : x.ReturnStopped K hK ξ test (fun _ => False)) :
    x.Stopped K hK ξ test where
  stop := h.stop
  stop_le := h.stop_le
  turn := h.turn
  stopTemperature := h.stopTemperature
  yields := h.yields
  settled := h.settled
  not_before := h.not_before
  met := fun hlt => (h.ended hlt).resolve_right (by rintro ⟨_, _, _, hf⟩; exact hf)

def ofStoppedFalse (h : x.Stopped K hK ξ test) :
    x.ReturnStopped K hK ξ test (fun _ => False) :=
  ofStopped h (fun _ _ hf => hf)

end ReturnStopped
end Trial

section Hard

variable {S O U : Type u} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] {T : ℕ}

/-- A hard-observation run stopped by either condition or return. -/
structure ReturnStoppedRun (x : Trial S O U T) (test : (S → ℝ) → Prop)
    (isReturn : U → Prop) where
  obs : ℕ → O
  halt : x.ReturnStopped x.gen.model.A x.gen.model.A_nonneg (pointStream obs) test isReturn

namespace ReturnStoppedRun

def ofStopped {x : Trial S O U T} {test : (S → ℝ) → Prop} {isReturn : U → Prop}
    (r : StoppedRun x test)
    (hnone : ∀ t (ht : t < r.halt.stop), ¬ isReturn (r.halt.turn t ht).action) :
    ReturnStoppedRun x test isReturn :=
  ⟨r.obs, Trial.ReturnStopped.ofStopped r.halt hnone⟩

def toStoppedFalse {x : Trial S O U T} {test : (S → ℝ) → Prop}
    (r : ReturnStoppedRun x test (fun _ => False)) : StoppedRun x test :=
  ⟨r.obs, r.halt.toStoppedFalse⟩

end ReturnStoppedRun

variable [Nonempty S] [Nonempty O]

/-- Learning reads exactly the fields shared with ordinary stopped runs:
observations, stop temperature, and stop.  Neither `ended` nor
`no_turn_after_return` enters the count update. -/
noncomputable def Concentrations.learnFromReturnStopped
    (c : Concentrations S O U T) {x : Trial S O U T}
    {test : (S → ℝ) → Prop} {isReturn : U → Prop}
    (η : ℝ) (hη : 0 ≤ η) (r : ReturnStoppedRun x test isReturn) :
    Concentrations S O U T :=
  c.learnSoftUpTo x η hη x.gen.model.A x.gen.model.A_nonneg (pointStream r.obs)
    (pointStream r.obs) (pointStream_nonneg r.obs)
    r.halt.stopTemperature r.halt.stop

theorem Concentrations.learnFromReturnStopped_ofStopped
    (c : Concentrations S O U T) {x : Trial S O U T}
    {test : (S → ℝ) → Prop} {isReturn : U → Prop}
    (η : ℝ) (hη : 0 ≤ η) (r : StoppedRun x test)
    (hnone : ∀ t (ht : t < r.halt.stop), ¬ isReturn (r.halt.turn t ht).action) :
    c.learnFromReturnStopped η hη (ReturnStoppedRun.ofStopped r hnone) =
      c.learnFromStopped η hη r := rfl

end Hard

end DarkTower.AIF
