import DarkTower.WarMachine.ThreeLevelSituatedRun
namespace DarkTower.WarMachine.ThreeLevelSituatedHandoff
open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.PolicyPrecision
open ThreeLevelSituatedRun SituatedBuildRunExists ActiveInferenceProfileDeepExample
set_option autoImplicit false
noncomputable section
local instance : DecidableEq PlanState := Classical.decEq _
def point {S : Type} [DecidableEq S] (s a : S) : ℝ := if a = s then 1 else 0
theorem nn {S : Type} [DecidableEq S] (s a : S) : 0 ≤ point s a :=
  ite_nonneg zero_le_one le_rfl

def state (b : Bool) : PlanState := (if b then {true} else ∅, upperState.2)
def link : Join Bool PlanState Bool Bool where
  descend := fun p _ s => ∑ b, p b * point (state b) s
  descend_nonneg := fun p _ h _ s => Finset.sum_nonneg fun b _ => mul_nonneg (h b) (nn _ _)
  descend_sum := by
    intro p _ h _
    rw [Finset.sum_comm]
    simpa [point] using h
  up := fun q b => q (state b)
  kernel := fun a s o => a s o + 1
  kernel_nonneg := fun _ h s o => add_nonneg (h s o) zero_le_one
def trial (b : Bool) : Trial Bool Bool (PUnit : Type) 1 where
  gen := ⟨⟨fun _ => point, fun _ => nn, fun _ _ => by simp [point],
    point, nn, fun _ => by simp [point], point b, nn b, by simp [point]⟩,
    Preference.constant (fun _ => 1) (fun _ => zero_le_one), Habit.uniform _⟩
  betaPrior := ⟨1, by norm_num⟩
  horizon_pos := Nat.one_pos
  novelty := fun _ _ => 0
  novelty_nonneg := fun _ _ => le_rfl
section
variable {S O U W : Type} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] [Fintype W] (x : Trial S O U 1)
  (k : S → W → ℝ) (pos : ∀ s w, 0 < k s w) (v : ℕ → W → ℝ)
  (hc : ∀ t o, 0 < x.gen.C.mass t o) (π : Policy U 1) (hp : 0 < x.gen.E.weight π)
local notation "hk" => (fun s w => le_of_lt (pos s w))
local notation "B" => x.softBeliefUnder k hk v
local notation "F" => x.softFreeEnergy k hk v
omit [Fintype U] [DecidableEq U] in
include hc hp in
private theorem live : ∃ p, 0 < x.gen.E.weight p ∧ F p 0 ≠ ⊤ ∧ x.gFrom B p 0 ≠ ⊤ := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (x.softBeliefUnder_isSome_of_pos k hk v pos π 0)
  refine ⟨π, hp, x.softFreeEnergy_ne_top_of_some k hk v π 0 ha, ?_⟩
  simp only [Trial.gFrom, ha, dif_pos Nat.one_pos]
  obtain ⟨g, hg⟩ := SituatedFixtureSettlesLower.expectedFreeEnergy_coe_of_pos
    (planningModel x.gen.model a) Nat.one_pos (restOfPolicy π 0) (x.gen.C.shift 0) (by simpa [Preference.shift])
  rw [hg, ← EReal.coe_sub]; exact EReal.coe_ne_top _
def halt : x.Stopped k hk v (fun _ => True) :=
  let h := x.exists_settledFrom B F 0 (fun p => x.softFreeEnergy_ne_bot k hk v p 0)
    (live x k pos v hc π hp)
  x.stoppedZero k hk v (fun _ => True) (Classical.choose h) (Classical.choose_spec h) trivial
include hc hp in
theorem estimate (s : S) (h : x.gen.model.q₀ = point s) (a : S) :
    (halt x k pos v hc π hp).estimate a = point s a := by
  let β := (halt x k pos v hc π hp).stopTemperature
  have sum : ∑ p, x.softPosteriorAt k hk v β 0 p = 1 := by
    apply PrecisionExists.sum_toReal_posterior _ _ _ _ (fun p => x.softFreeEnergy_ne_bot k hk v p 0)
      (fun p => x.gFrom_ne_bot B p 0)
    obtain ⟨p, he, hf, hg⟩ := live x k pos v hc π hp
    exact ⟨p, (PrecisionExists.weightOf_ne_zero_iff _ _ _).mpr ⟨he.ne', hf, hg⟩⟩
  change ∑ p, x.softPosteriorAt k hk v β 0 p * x.softSmoothedMassUpTo k v 0 p 0 a = _
  rw [← one_mul (point s a), ← sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => congrArg (_ * ·) ?_
  simp [Trial.softSmoothedMassUpTo, Smoothing.smoothed_zero, Smoothing.evidence,
    Smoothing.fwd, h, point, Trial.streamLikelihood, (softLikelihood_pos k pos (v 0) s).ne']
  by_cases e : a = s <;> simp [e, (softLikelihood_pos k pos (v 0) s).ne']
end
def level : Level PlanState :=
  planLevel (R := Fin 3) (1 / 10) (by norm_num) (situatedCascadeHabitLink squares actionHabit)
    SituatedFixtureSettlesUpper.x ⟨1, by norm_num⟩ Nat.one_pos lowerTest (fun _ => True)
    (fun _ => False) 0 le_rfl
def seed : level.State := actionCounts
def hand (b : Bool) := link.hand (point b) (nn b) (by simp [point]) (level.prior seed)
def p (b : Bool) := SituatedFixtureSettlesUpper.x.withInitial (hand b).first.p
  (hand b).first.nonneg (hand b).first.sum_one
theorem first (b : Bool) : (p b).gen.model.q₀ = point (state b) := by
  funext s; cases b <;> simp [p, Trial.withInitial, hand, Join.hand, link, point]
theorem startMass (b o : Bool) :
    (∑ s, if s.start = (state o).start then (p b).gen.model.q₀ s else 0) = point b o := by
  rw [first, Finset.sum_eq_single (state b)]
  · cases b <;> cases o <;> simp [point, state, SituatedBuildState.start]
  · intro s _ h; simp [point, h]
  · simp
def forecast (b : Bool) := (p b).gen.model.A (state b)
def action (b : Bool) :=
  let x := SituatedFixtureSettlesLower.lowerTrial (forecast b) ((p b).gen.model.A_nonneg _) ((p b).gen.model.A_colsum _)
  let h := SituatedFixtureSettlesLower.lowerTrial_settled_zero_exists (forecast b)
    ((p b).gen.model.A_nonneg _) ((p b).gen.model.A_colsum _) lowerObs
  ReturnStoppedReadingRun.ofStoppedReadingFalse (stoppedReadingRunZero x lowerObs id lowerTest
    (Classical.choose h) (Classical.choose_spec h) (x.softStateEstimateUpTo_nonneg _ _ _ _ _ _ ∅))

def build (b : Bool) : level.Run seed (hand b) where
  passedState := fun _ => (action b).halt.lastEstimate
  halt := halt (p b) SituatedFixtureSettlesUpper.K (fun s w => softEndKernel_pos (by norm_num) s w)
    (fun _ => (action b).halt.lastEstimate) (fun _ _ => one_pos) SituatedFixtureSettlesUpper.policy
    SituatedFixtureSettlesUpper.policy_habit_pos
  predicted := fun _ => forecast b
  predicted_nonneg := fun _ => (p b).gen.model.A_nonneg _
  predicted_sum := fun _ => (p b).gen.model.A_colsum _
  predicted_eq := by
    intro t ht out _ o
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    rw [Trial.predictedOutcomeAt_zero_eq]
    change forecast b o = ∑ s, (p b).gen.model.A s o * (p b).gen.model.q₀ s
    simp [first, point, forecast]
  lower := fun t => if t = 0 then actionCounts else actionCounts.learnFromReturnStoppedReading 0 le_rfl (action b)
  lower_zero := rfl
  run := fun t ht => by cases Nat.eq_zero_of_le_zero ht; exact action b
  ascended := fun t ht => by cases Nat.eq_zero_of_le_zero ht; rfl
  carried := fun t ht => by cases Nat.eq_zero_of_le_zero ht; rfl

def zeroRun (b : Bool) : TaskRun level link (trial b) seed (fun _ => True) where
  passedState := fun _ => level.estimate (build b)
  halt := halt (trial b) (link.kernel (trial b).gen.model.A)
    (fun s o => add_pos_of_nonneg_of_pos (nn s o) one_pos) _ (fun _ _ => one_pos)
    (fun _ => ()) (by norm_num [trial, Habit.uniform])
  predicted := fun _ => point b
  predicted_nonneg := fun _ => nn b
  predicted_sum := fun _ => by simp [point]
  predicted_eq := by
    intro t ht out _ o
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    rw [Trial.predictedOutcomeAt_zero_eq]
    simp [trial, point]
  lowerState := fun t => if t = 0 then seed else level.next (build b)
  lowerState_zero := rfl
  run := fun t ht => by cases Nat.eq_zero_of_le_zero ht; exact build b
  ascended := fun t ht => by cases Nat.eq_zero_of_le_zero ht; rfl
  carried := fun t ht => by cases Nat.eq_zero_of_le_zero ht; rfl

theorem received (b : Bool) : (zeroRun b).passedState 0 = (build b).halt.estimate :=
  (zeroRun b).ascended 0 (Nat.zero_le _)
theorem evidence (b o : Bool) : link.up ((zeroRun b).passedState 0) o = point b o := by
  rw [received]
  change (build b).halt.estimate (state o) = _
  rw [show (build b).halt.estimate (state o) = point (state b) (state o) from
    estimate (p b) _ (fun s w => softEndKernel_pos (by norm_num) s w) _ (fun _ _ => one_pos)
      SituatedFixtureSettlesUpper.policy SituatedFixtureSettlesUpper.policy_habit_pos (state b) (first b) _]
  cases b <;> cases o <;> simp [point, state]
theorem swapped : ¬ ∃ r : TaskRun level link (trial false) seed (fun _ => True),
    r.predicted 0 = point false ∧
    (link.hand (r.predicted 0) (r.predicted_nonneg 0) (r.predicted_sum 0)
      (level.prior (r.lowerState 0))).first.p = point (state true) := by
  rintro ⟨r, h, bad⟩
  change link.descend (r.predicted 0) (level.prior (r.lowerState 0)).p = _ at bad
  rw [h, r.lowerState_zero] at bad
  simpa [point, state] using congrFun ((first false).symm.trans bad) (state false)
end
end DarkTower.WarMachine.ThreeLevelSituatedHandoff
