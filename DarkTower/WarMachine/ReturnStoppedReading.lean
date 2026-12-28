import DarkTower.AIF.StoppedReading
import DarkTower.WarMachine.ReturnEarlyExample

/-!
# Return-aware stopping on a selected state estimate

Friston et al. 2018 pass the expected initial lower state upward
(`futon2/holes/labs/wm-contract/refs/friston2018deep.pdf.txt:411`, `:847`) and
do not include an operator-return action.  Testing the last state, ending a run
when return is enacted, and treating that as a typed ending are War Machine
choices.  This record combines those choices without changing either existing
stopping record.

This module lives under `WarMachine`, rather than `AIF`, because its
conversions target `Trial.ReturnStopped` and its ending type is
`ActiveInferenceProfileDeep.DeepActionEnding`, both declared in War Machine
modules.
-/

namespace DarkTower.AIF

open PolicyPrecision

universe u

namespace Trial

variable {S O U : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
  {T : ℕ} (x : Trial S O U T)
  {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ)
  (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ)

/-- A trial read until its selector-indexed test holds or its preceding action
is a return.  The selector is `id` for a last-state test. -/
structure ReturnStoppedReading (sel : ℕ → ℕ) (test : (S → ℝ) → Prop)
    (isReturn : U → Prop) where
  stop : ℕ
  stop_le : stop ≤ T
  turn : ∀ t, t < stop → TurnOutput U
  stopTemperature : PolicyTemperature
  yields : ∀ t (h : t < stop),
    x.SoftYields K hK ξ t (lt_of_lt_of_le h stop_le) (turn t h)
  settled : x.SettledFrom (x.softBeliefUnder K hK ξ)
    (x.softFreeEnergy K hK ξ) stopTemperature stop
  not_before : ∀ t (h : t < stop),
    ¬ test (x.softStateEstimateUpTo K hK ξ (turn t h).temperature t (sel t))
  ended : stop < T →
    test (x.softStateEstimateUpTo K hK ξ stopTemperature stop (sel stop)) ∨
      ∃ t, ∃ h : t < stop, t + 1 = stop ∧ isReturn (turn t h).action
  no_turn_after_return : ∀ t (h : t < stop),
    isReturn (turn t h).action → t + 1 = stop

namespace ReturnStoppedReading

variable {x K hK ξ} {sel : ℕ → ℕ} {test : (S → ℝ) → Prop}
  {isReturn : U → Prop}

/-- The estimate inspected by the stopping test. -/
noncomputable def testEstimate
    (r : x.ReturnStoppedReading K hK ξ sel test isReturn) (s : S) : ℝ :=
  x.softStateEstimateUpTo K hK ξ r.stopTemperature r.stop (sel r.stop) s

/-- The state estimate at the stopping index, passed to the upper level. -/
noncomputable def lastEstimate
    (r : x.ReturnStoppedReading K hK ξ sel test isReturn) (s : S) : ℝ :=
  x.softStateEstimateUpTo K hK ξ r.stopTemperature r.stop r.stop s

theorem lastEstimate_nonneg
    (r : x.ReturnStoppedReading K hK ξ sel test isReturn) (s : S) :
    0 ≤ r.lastEstimate s :=
  x.softStateEstimateUpTo_nonneg K hK ξ _ _ _ s

/-- The last enacted action is a return. -/
def Returned (r : x.ReturnStoppedReading K hK ξ sel test isReturn) : Prop :=
  ∃ t, ∃ ht : t < r.stop,
    t + 1 = r.stop ∧ isReturn (r.turn t ht).action

/-- No return action can be followed by another turn. -/
theorem returned_last (r : x.ReturnStoppedReading K hK ξ sel test isReturn)
    {t : ℕ} (ht : t < r.stop) (hr : isReturn (r.turn t ht).action) :
    t + 1 = r.stop := r.no_turn_after_return t ht hr

/-- An ordinary selected-index stop with no return becomes return-aware. -/
def ofStoppedReading
    (r : x.StoppedReading K hK ξ sel test)
    (hnone : ∀ t (ht : t < r.stop), ¬ isReturn (r.turn t ht).action) :
    x.ReturnStoppedReading K hK ξ sel test isReturn where
  stop := r.stop
  stop_le := r.stop_le
  turn := r.turn
  stopTemperature := r.stopTemperature
  yields := r.yields
  settled := r.settled
  not_before := r.not_before
  ended := fun hlt => Or.inl (r.met hlt)
  no_turn_after_return := fun t ht hr => (hnone t ht hr).elim

/-- With an impossible return, the return-aware record is ordinary stopping. -/
def toStoppedReadingFalse
    (r : x.ReturnStoppedReading K hK ξ sel test (fun _ => False)) :
    x.StoppedReading K hK ξ sel test where
  stop := r.stop
  stop_le := r.stop_le
  turn := r.turn
  stopTemperature := r.stopTemperature
  yields := r.yields
  settled := r.settled
  not_before := r.not_before
  met := fun hlt => (r.ended hlt).resolve_right
    (by rintro ⟨_, _, _, hf⟩; exact hf)

def ofStoppedReadingFalse (r : x.StoppedReading K hK ξ sel test) :
    x.ReturnStoppedReading K hK ξ sel test (fun _ => False) :=
  ofStoppedReading r (fun _ _ hf => hf)

theorem toStoppedReadingFalse_ofStoppedReadingFalse
    (r : x.StoppedReading K hK ξ sel test) :
    toStoppedReadingFalse (ofStoppedReadingFalse r) = r := by cases r; rfl

theorem toStoppedReadingFalse_stop
    (r : x.ReturnStoppedReading K hK ξ sel test (fun _ => False)) :
    r.toStoppedReadingFalse.stop = r.stop := rfl

theorem toStoppedReadingFalse_turn
    (r : x.ReturnStoppedReading K hK ξ sel test (fun _ => False))
    : r.toStoppedReadingFalse.turn = r.turn := rfl

theorem toStoppedReadingFalse_lastEstimate
    (r : x.ReturnStoppedReading K hK ξ sel test (fun _ => False)) :
    r.toStoppedReadingFalse.lastEstimate = r.lastEstimate := rfl

/-- Selector zero is exactly the existing first-state return record. -/
def toReturnStopped
    (r : x.ReturnStoppedReading K hK ξ (fun _ => 0) test isReturn) :
    x.ReturnStopped K hK ξ test isReturn where
  stop := r.stop
  stop_le := r.stop_le
  turn := r.turn
  stopTemperature := r.stopTemperature
  yields := r.yields
  settled := r.settled
  not_before := r.not_before
  ended := r.ended
  no_turn_after_return := r.no_turn_after_return

def ofReturnStopped (r : x.ReturnStopped K hK ξ test isReturn) :
    x.ReturnStoppedReading K hK ξ (fun _ => 0) test isReturn where
  stop := r.stop
  stop_le := r.stop_le
  turn := r.turn
  stopTemperature := r.stopTemperature
  yields := r.yields
  settled := r.settled
  not_before := r.not_before
  ended := r.ended
  no_turn_after_return := r.no_turn_after_return

theorem toReturnStopped_ofReturnStopped
    (r : x.ReturnStopped K hK ξ test isReturn) :
    toReturnStopped (ofReturnStopped r) = r := by cases r; rfl

theorem ofReturnStopped_toReturnStopped
    (r : x.ReturnStoppedReading K hK ξ (fun _ => 0) test isReturn) :
    ofReturnStopped (toReturnStopped r) = r := by cases r; rfl

theorem toReturnStopped_stop
    (r : x.ReturnStoppedReading K hK ξ (fun _ => 0) test isReturn) :
    r.toReturnStopped.stop = r.stop := rfl

theorem toReturnStopped_turn
    (r : x.ReturnStoppedReading K hK ξ (fun _ => 0) test isReturn)
    : r.toReturnStopped.turn = r.turn := rfl

theorem toReturnStopped_testEstimate
    (r : x.ReturnStoppedReading K hK ξ (fun _ => 0) test isReturn) :
    r.toReturnStopped.estimate = r.testEstimate := rfl

/-- A return record with a constantly-false test can use any selector, because
the selector cannot affect either test obligation. -/
def ofReturnStoppedFalse
    (r : x.ReturnStopped K hK ξ (fun _ => False) isReturn)
    (sel : ℕ → ℕ) :
    x.ReturnStoppedReading K hK ξ sel (fun _ => False) isReturn where
  stop := r.stop
  stop_le := r.stop_le
  turn := r.turn
  stopTemperature := r.stopTemperature
  yields := r.yields
  settled := r.settled
  not_before := by simp
  ended := fun hlt => Or.inr ((r.ended hlt).resolve_left (by simp))
  no_turn_after_return := r.no_turn_after_return

end ReturnStoppedReading
end Trial

section Hard

variable {S O U : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U] {T : ℕ}

/-- A hard-observation run stopped by a selector-indexed test or return. -/
structure ReturnStoppedReadingRun (x : Trial S O U T) (sel : ℕ → ℕ)
    (test : (S → ℝ) → Prop) (isReturn : U → Prop) where
  obs : ℕ → O
  halt : x.ReturnStoppedReading x.gen.model.A x.gen.model.A_nonneg
    (pointStream obs) sel test isReturn

end Hard

end DarkTower.AIF

namespace DarkTower.WarMachine

open DarkTower.AIF

namespace ReturnStoppedReading

open ActiveInferenceProfileDeep

universe u

variable {S O U : Type u} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
  {T : ℕ} {x : Trial S O U T} {sel : ℕ → ℕ}
  {test : (S → ℝ) → Prop} {isReturn : U → Prop}

/-- The three exact return-aware endings, shared with the existing record. -/
noncomputable def ending [DecidablePred isReturn]
    (r : ReturnStoppedReadingRun x sel test isReturn) : DeepActionEnding := by
  classical
  exact if r.halt.Returned then .returned
    else if r.halt.stop < T then .settled else .lengthReached

theorem ending_returned_iff [DecidablePred isReturn]
    (r : ReturnStoppedReadingRun x sel test isReturn) :
    ending r = .returned ↔ r.halt.Returned := by
  classical
  by_cases h : r.halt.Returned
  · simp [ending, h]
  · by_cases hlt : r.halt.stop < T <;> simp [ending, h, hlt]

theorem ending_settled_iff [DecidablePred isReturn]
    (r : ReturnStoppedReadingRun x sel test isReturn) :
    ending r = .settled ↔ ¬ r.halt.Returned ∧ r.halt.stop < T := by
  classical
  by_cases h : r.halt.Returned
  · simp [ending, h]
  · by_cases hlt : r.halt.stop < T <;> simp [ending, h, hlt]

theorem ending_lengthReached_iff [DecidablePred isReturn]
    (r : ReturnStoppedReadingRun x sel test isReturn) :
    ending r = .lengthReached ↔ ¬ r.halt.Returned ∧ r.halt.stop = T := by
  classical
  by_cases h : r.halt.Returned
  · simp [ending, h]
  · by_cases hlt : r.halt.stop < T
    · have hne : r.halt.stop ≠ T := by omega
      simp [ending, h, hlt, hne]
    · have heq : r.halt.stop = T :=
        Nat.le_antisymm r.halt.stop_le (Nat.le_of_not_gt hlt)
      simp [ending, h, heq]

theorem ending_pairwise_disjoint :
    DeepActionEnding.returned ≠ .settled ∧
    DeepActionEnding.returned ≠ .lengthReached ∧
    DeepActionEnding.settled ≠ .lengthReached :=
  deepActionEnding_pairwise_disjoint

theorem ending_exhaustive [DecidablePred isReturn]
    (r : ReturnStoppedReadingRun x sel test isReturn) :
    ending r = .returned ∨ ending r = .settled ∨
      ending r = .lengthReached := by
  classical
  unfold ending
  split_ifs <;> simp

end ReturnStoppedReading

/-! ## Concrete nontrivial return instance -/

namespace ReturnStoppedReadingExample

open ReturnEarlyExample

noncomputable def halt :=
  Trial.ReturnStoppedReading.ofReturnStoppedFalse earlyReturn id

noncomputable def run : ReturnStoppedReadingRun trial id (fun _ => False)
    (fun u => u = returnAction) where
  obs := obs
  halt := halt

theorem run_stop : run.halt.stop = 1 := rfl

theorem run_returned : run.halt.Returned := by
  refine ⟨0, ?_, rfl, ?_⟩
  · rw [run_stop]
    norm_num
  ·
    change (earlyTurn 0 (by norm_num)).action = returnAction
    simpa [earlyTurn] using turnZero_action

theorem run_ending : ReturnStoppedReading.ending run =
    ActiveInferenceProfileDeep.DeepActionEnding.returned :=
  (ReturnStoppedReading.ending_returned_iff run).2 run_returned

end ReturnStoppedReadingExample
end DarkTower.WarMachine
