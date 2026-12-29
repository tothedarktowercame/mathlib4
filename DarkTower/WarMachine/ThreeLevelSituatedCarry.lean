import DarkTower.WarMachine.ThreeLevelSituatedRun
import DarkTower.WarMachine.SituatedFixtureSettlesLowerGeneral
import DarkTower.AIF.PredictedOutcomeSuccessor
namespace DarkTower.WarMachine.ThreeLevelSituatedCarry
open DarkTower.AIF DarkTower.AIF.PolicyPrecision
open ThreeLevelSituatedRun ThreeLevelSituatedRun.Example SituatedBuildRunExists
open ActiveInferenceProfileDeepExample
set_option autoImplicit false
noncomputable section
private theorem admissible (v : ℕ → PUnit → ℝ) :
    task.SuccessorPredictionAdmissible task.gen.model.A task.gen.model.A_nonneg v 0 := by
  let π : Policy PUnit 1 := fun _ => ()
  have pos : ∀ s o, 0 < task.gen.model.A s o := by
    intro s o; change 0 < 1 / ∑ _ : PUnit, (1 : ℝ); simp
  have hb := task.softBeliefUnder_isSome_of_pos _ task.gen.model.A_nonneg v pos π 0
  refine ⟨π, by norm_num [task, taskCounts, Concentrations.trial, Habit.uniform], hb, ?_⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hb
  simp only [Trial.gFrom, ha, dif_pos Nat.one_pos]
  obtain ⟨g, hg⟩ := SituatedFixtureSettlesLower.expectedFreeEnergy_coe_of_pos
    (planningModel task.gen.model a) Nat.one_pos (restOfPolicy π 0) (task.gen.C.shift 0)
    (by intros; norm_num [task, taskCounts, Concentrations.trial, Concentrations.preference,
      Preference.shift, Preference.constant])
  rw [hg, ← EReal.coe_sub]; exact EReal.coe_ne_top _
def halt (v : ℕ → PUnit → ℝ) :
    task.Stopped task.gen.model.A task.gen.model.A_nonneg v (fun _ => False) :=
  let h := task.exists_softYields _ _ v 0 Nat.one_pos
    (fun p => task.softFreeEnergy_ne_bot _ _ v p 0) (by
      obtain ⟨p, he, hb, hg⟩ := admissible v
      exact ⟨p, he, task.softFreeEnergy_ne_top_of_some _ _ v p 0
        (Option.isSome_iff_exists.mp hb).choose_spec, hg⟩)
  { stop := 1
    stop_le := le_rfl
    turn := fun _ _ => Classical.choose h
    stopTemperature := task.betaPrior
    yields := by
      intro t ht; obtain rfl : t = 0 := by omega
      exact Classical.choose_spec h
    settled := (task.settledFrom_last_iff _ _ _).mpr rfl
    not_before := by simp
    met := by simp }
def hand (l : Level PlanState) (a : l.State) :=
  join.hand (task.gen.model.A ()) (task.gen.model.A_nonneg ()) (task.gen.model.A_colsum ()) (l.prior a)
section
variable (l : Level PlanState) (a : l.State) (r : l.Run a (hand l a))
  (s : l.Run (l.next r) (hand l (l.next r)))
def states : ℕ → l.State
  | 0 => a
  | 1 => l.next r
  | _ + 2 => l.next s
def visits : ∀ t, t ≤ 1 → l.Run (states l a r s t) (hand l (states l a r s t))
  | 0, _ => r
  | 1, _ => s
  | _ + 2, h => by omega
def estimates : ℕ → PlanState → ℝ
  | 0 => l.estimate r
  | _ + 1 => l.estimate s

theorem slot0 : estimates l a r s 0 = l.estimate (visits l a r s 0 (Nat.zero_le _)) ∧
    states l a r s 1 = l.next (visits l a r s 0 (Nat.zero_le _)) := ⟨rfl, rfl⟩
theorem slot1 : estimates l a r s 1 = l.estimate (visits l a r s 1 le_rfl) ∧
    states l a r s 2 = l.next (visits l a r s 1 le_rfl) := ⟨rfl, rfl⟩

def two : TaskRun l join task a (fun _ => False) where
  passedState := estimates l a r s
  halt := halt _
  predicted := fun _ => task.gen.model.A ()
  predicted_nonneg := fun _ => task.gen.model.A_nonneg ()
  predicted_sum := fun _ => task.gen.model.A_colsum ()
  predicted_eq := by
    intro t ht out _ o
    have h : ∑ u, task.predictedOutcomeAt task.gen.model.A task.gen.model.A_nonneg
        (fun _ _ => 1) out t u = 1 := by
      match t with
      | 0 => exact task.predictedOutcomeAt_zero_sum _ _ _ _
      | 1 => exact task.predictedOutcomeAt_succ_sum _ _ _ _ 0 Nat.one_pos (admissible _)
      | _ + 2 => change _ ≤ 1 at ht; omega
    cases o; simpa [join] using (task.gen.model.A_colsum ()).trans h.symm
  lowerState := states l a r s
  lowerState_zero := rfl
  run := visits l a r s
  ascended := fun t h => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl
    · exact (slot0 l a r s).1
    · exact (slot1 l a r s).1
  carried := fun t h => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl
    · exact (slot0 l a r s).2
    · exact (slot1 l a r s).2
end
local instance : DecidableEq PlanState := Classical.decEq _
def level : Level PlanState :=
  planLevel (R := Fin 3) (1 / 10) (by norm_num) (situatedCascadeHabitLink squares actionHabit)
    SituatedFixtureSettlesUpper.x ⟨1, by norm_num⟩ Nat.one_pos lowerTest (fun _ => True)
    (fun _ => False) 1 zero_le_one
def action (a : level.State) :=
  let x := SituatedFixtureSettlesLowerGeneral.lowerTrial a ⟨1, by norm_num⟩ Nat.one_pos
    predicted predicted_nonneg predicted_sum
  let h := SituatedFixtureSettlesLowerGeneral.lowerTrial_settled_zero_exists a ⟨1, by norm_num⟩
    Nat.one_pos predicted predicted_nonneg predicted_sum lowerObs
  ReturnStoppedReadingRun.ofStoppedReadingFalse (stoppedReadingRunZero x lowerObs id lowerTest
    (Classical.choose h) (Classical.choose_spec h) (x.softStateEstimateUpTo_nonneg _ _ _ _ _ _ ∅))
def build (a : level.State) : level.Run a (hand level a) where
  passedState := fun _ => (action a).halt.lastEstimate
  halt := SituatedFixtureSettlesUpper.x.stoppedZero _ _ _ _ _
    (SituatedFixtureSettlesUpper.settledZero_spec _) trivial
  predicted := fun _ => predicted
  predicted_nonneg := fun _ => predicted_nonneg
  predicted_sum := fun _ => predicted_sum
  predicted_eq := by
    intro t ht out _ o
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    exact (Trial.predictedOutcomeAt_zero_eq _ _ _ _ out o).symm
  lower := fun t => if t = 0 then a else a.learnFromReturnStoppedReading 1 zero_le_one (action a)
  lower_zero := rfl
  run := fun t h => by cases Nat.eq_zero_of_le_zero h; exact action a
  ascended := fun t h => by cases Nat.eq_zero_of_le_zero h; rfl
  carried := fun t h => by cases Nat.eq_zero_of_le_zero h; rfl

def first := build actionCounts
def second := build (level.next first)
def oneRun := two level actionCounts first second
theorem stop : oneRun.halt.stop = 1 := rfl
theorem reached : oneRun.run 0 (Nat.zero_le _) = first ∧
    oneRun.run 1 (by rw [stop]) = second := ⟨rfl, rfl⟩
theorem learned : oneRun.lowerState 1 =
    actionCounts.learnFromReturnStoppedReading 1 zero_le_one (action actionCounts) :=
  oneRun.carried 0 (Nat.zero_le _)
theorem count : (oneRun.lowerState 1).c 0 = 2 := by
  rw [learned]
  change (1 : ℝ) + 1 * ∑ t ∈ Finset.range 1, pointStream lowerObs t 0 = 2
  norm_num [pointStream, lowerObs]
theorem received : oneRun.passedState 0 = first.halt.estimate ∧
    oneRun.passedState 1 = second.halt.estimate :=
  ⟨oneRun.ascended 0 (Nat.zero_le _), oneRun.ascended 1 (by rw [stop])⟩
theorem noReset (r : TaskRun level join task actionCounts (fun _ => False)) :
    r.lowerState 1 ≠ actionCounts := by
  let p := r.run 0 (Nat.zero_le _)
  let a := p.run 0 (Nat.zero_le _)
  have h : r.lowerState 1 = p.lower (p.halt.stop + 1) := r.carried 0 (Nat.zero_le _)
  rw [Nat.eq_zero_of_le_zero (p.halt.stop_le_of_test 0 trivial), p.carried _ (Nat.zero_le _)] at h
  let o := a.obs 0
  have pos : 0 < ∑ t ∈ Finset.range (a.halt.stop + 1), pointStream a.obs t o :=
    Finset.sum_pos' (fun t _ => pointStream_nonneg _ _ _) ⟨0, by simp, by simp [o, pointStream]⟩
  have hc := congrArg (fun q : level.State => q.c o) h
  change (r.lowerState 1).c o = (p.lower 0).c o +
    1 * ∑ t ∈ Finset.range (a.halt.stop + 1), pointStream a.obs t o at hc
  intro reset; rw [reset, one_mul] at hc
  linarith [congrArg (fun q : level.State => q.c o) (p.lower_zero.trans r.lowerState_zero)]
end
end DarkTower.WarMachine.ThreeLevelSituatedCarry
