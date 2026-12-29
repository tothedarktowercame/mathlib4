import DarkTower.WarMachine.ThreeLevelSituatedRun
import DarkTower.WarMachine.SituatedReturnBuildRunReturned
namespace DarkTower.WarMachine.ThreeLevelSituatedReturn
open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.PolicyPrecision
open ThreeLevelSituatedRun ThreeLevelSituatedRun.Example ActiveInferenceProfileDeepExample
open SituatedReturnEmptyUnit SituatedReturnBuildRunReturned
open SituatedReturnActionFixture (returnPolicy returnPartial)
set_option maxRecDepth 10000
noncomputable section
local instance : DecidableEq SituatedBuildRunExists.PlanState := Classical.decEq _
local instance : DecidablePred isReturn := fun _ => by unfold isReturn; infer_instance
abbrev S := SituatedBuildRunExists.PlanState
abbrev X := SituatedReturnPlanFixture.x
abbrev β : PolicyTemperature := ⟨1, by norm_num⟩
def habit : HabitLink PlanOutcome (Policy (Finset (Fin 2)) 1) where
  toPolicy := fun o π => if o.1.2 = start then
    (situatedCascadeHabitLink squares emptyReturnHabit).toPolicy o π
    else if π = returnPolicy then 1 else 0
  nonneg := by
    intro o π; split
    · exact (situatedCascadeHabitLink squares emptyReturnHabit).nonneg _ _
    · split <;> norm_num
def level : Level S :=
  planLevel (R := Fin 3) (1 / 10) (by norm_num) habit X β Nat.one_pos
    (fun _ => False) (fun _ => True) isReturn 0 le_rfl
def hand : HandedDown S := ⟨level.prior actionCounts⟩
def alt : S := (∅, ∅, returnPartial, (fun _ => false), false)
def other : HandedDown S := ⟨⟨fun s => if s = alt then 1 else 0,
  fun _ => ite_nonneg zero_le_one le_rfl, by simp⟩⟩
def lower (p : PlanOutcome → ℝ) (hp : ∀ o, 0 ≤ p o) (hs : ∑ o, p o = 1) :=
  (fixtureTrial p hp hs β).withHabit (habit.descend p hp)
theorem same : lower predictedZero predictedZero_nonneg predictedZero_sum =
    fixtureTrial predictedZero predictedZero_nonneg predictedZero_sum β := by
  apply congrArg (Trial.withHabit (fixtureTrial predictedZero predictedZero_nonneg predictedZero_sum β))
  unfold HabitLink.descend; congr 1; funext π
  refine Finset.sum_congr rfl fun o _ => ?_
  by_cases he : o.1.2 = start
  · simp [habit, he]
  · have hz : predictedZero o = 0 := by
      unfold predictedZero; rw [Trial.predictedOutcomeAt_zero_eq]
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [SituatedReturnPlanFixture.x, CascadeBuild.situatedOpenBuildTrial, Readers.situatedOpenModel, Readers.situatedOpenA]; grind
    rw [hz, mul_zero, mul_zero]
def q := X.gen.model.A alt
def attempt := lower q (X.gen.model.A_nonneg alt) (X.gen.model.A_colsum alt)
theorem dominates (π : Policy (Finset (Fin 2)) 1) (hne : π ≠ returnPolicy) :
    attempt.gen.E.weight π < attempt.gen.E.weight returnPolicy := by
  change (∑ o, habit.toPolicy o π * q o) < ∑ o, habit.toPolicy o returnPolicy * q o
  have eq (p : Policy (Finset (Fin 2)) 1) :
      (∑ o, habit.toPolicy o p * q o) = if p = returnPolicy then 1 else 0 := by
    conv_rhs => rw [← mul_one (if p = returnPolicy then (1 : ℝ) else 0), ← X.gen.model.A_colsum alt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases h : q o = 0
    · simp [q] at h; simp [q, h]
    have e := Readers.situatedOpenA_snapshot_of_pos Readers.situatedReadersFixture
      (lt_of_le_of_ne (X.gen.model.A_nonneg alt o) (Ne.symm h))
    have hn : o.1.2 ≠ start := by rw [e]; simp [alt, SituatedBuildState.build, returnPartial, start]
    simp [habit, hn, q, X.gen.model.A_colsum]
  rw [eq, eq]; simp [hne]
theorem pick {T : Type} [Fintype T] [DecidableEq T] (x : Trial T (Fin 3) (Finset (Fin 2)) 1)
    (e : Habit (Policy (Finset (Fin 2)) 1)) (hw : ∀ π, π ≠ returnPolicy → e.weight π < e.weight returnPolicy)
    (fg : ∀ π π', x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream lowerObs) π 0 =
      x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream lowerObs) π' 0)
    (ft : x.softFreeEnergy x.gen.model.A x.gen.model.A_nonneg (pointStream lowerObs) returnPolicy 0 ≠ ⊤)
    (gg : ∀ π π', x.gFrom (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream lowerObs)) π 0 =
      x.gFrom (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream lowerObs)) π' 0)
    (gt : x.gFrom (x.softBeliefUnder x.gen.model.A x.gen.model.A_nonneg (pointStream lowerObs)) returnPolicy 0 ≠ ⊤) :
    ∃ r, (x.withHabit e).SoftYields x.gen.model.A x.gen.model.A_nonneg (pointStream lowerObs) 0 Nat.one_pos r ∧ r.action = {1} := by
  let y := x.withHabit e
  have act := SelectsOfEqualScores.softYields_action_eq y _ _ _ {1} fg ft (y.softFreeEnergy_ne_bot _ _ _ _ _) gg gt (y.gFrom_ne_bot _ _ _) hw
  obtain ⟨r, hr⟩ := y.exists_softYields x.gen.model.A x.gen.model.A_nonneg (pointStream lowerObs) 0 Nat.one_pos
    (fun p => y.softFreeEnergy_ne_bot _ _ _ p 0)
    ⟨returnPolicy, lt_of_le_of_lt (e.nonneg _) (hw emptyPolicy (by intro h; simpa [emptyPolicy, returnPolicy] using congrFun h 0)), ft, gt⟩
  exact ⟨r, hr, act r hr⟩
def turnExists := pick (fixtureTrial q (X.gen.model.A_nonneg alt) (X.gen.model.A_colsum alt) β) _ dominates
  (softFreeEnergy_zero_eq q _ _ β lowerObs) (softFreeEnergy_zero_ne_top q _ _ β lowerObs returnPolicy)
  (gFrom_zero_eq q _ _ β lowerObs) (gFrom_zero_ne_top q _ _ β lowerObs returnPolicy)
def lengthAction : ReturnStoppedReadingRun attempt id (fun _ => False) isReturn where
  obs := lowerObs
  halt := {
    stop := 1, stop_le := le_rfl
    turn := fun _ _ => Classical.choose turnExists, stopTemperature := β
    yields := by
      intro t ht; cases Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht); exact (Classical.choose_spec turnExists).1
    settled := (attempt.settledFrom_last_iff _ _ _).mpr rfl
    not_before := by simp, ended := by omega
    no_turn_after_return := by intros; omega }
def returnedAction := (congrArg (fun x => ReturnStoppedReadingRun x id (fun _ => False) isReturn)
  same.symm).mp reachedRunZero
def p (d : HandedDown S) := X.withInitial d.first.p d.first.nonneg d.first.sum_one
def build (d : HandedDown S) (P : PlanOutcome → ℝ) (hp : ∀ o, 0 ≤ P o) (hs : ∑ o, P o = 1)
    (eq : ∀ o, P o = ∑ s, X.gen.model.A s o * d.first.p s)
    (a : ReturnStoppedReadingRun (lower P hp hs) id (fun _ => False) isReturn) : level.Run actionCounts d :=
  let v := fun _ : ℕ => a.halt.lastEstimate
  let k := SituatedReturnPlanFixture.K; let hk := SituatedReturnPlanFixture.hK; let x := p d
  let h : ∃ t, x.SettledFrom (x.softBeliefUnder k hk v) (x.softFreeEnergy k hk v) t 0 := by
    let π := SituatedReturnPlanFixture.addReturnSquarePolicy
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (x.softBeliefUnder_isSome_of_pos k hk v
      (fun s w => softEndKernel_pos (by norm_num) s w) π 0)
    apply x.exists_settledFrom _ _ _ (fun π => x.softFreeEnergy_ne_bot k hk v π 0)
    refine ⟨π, SituatedReturnPlanFixture.planHabit_policy_pos, x.softFreeEnergy_ne_top_of_some k hk v π 0 hb, ?_⟩
    simp only [Trial.gFrom, hb, dif_pos Nat.one_pos]
    obtain ⟨g, hg⟩ := SituatedFixtureSettlesLower.expectedFreeEnergy_coe_of_pos
      (planningModel x.gen.model b) Nat.one_pos (restOfPolicy π 0) (x.gen.C.shift 0) (fun _ _ => one_pos)
    rw [hg, ← EReal.coe_sub]; exact EReal.coe_ne_top _
  { passedState := v, halt := (p d).stoppedZero k hk v _ (Classical.choose h) (Classical.choose_spec h) trivial
    predicted := fun _ => P, predicted_nonneg := fun _ => hp, predicted_sum := fun _ => hs
    predicted_eq := by intro t ht out _ o; cases Nat.eq_zero_of_le_zero ht; exact eq o
    lower := fun t => if t = 0 then actionCounts else actionCounts.learnFromReturnStoppedReading 0 le_rfl a, lower_zero := rfl
    run := fun t ht => by cases Nat.eq_zero_of_le_zero ht; exact a
    ascended := fun t ht => by cases Nat.eq_zero_of_le_zero ht; rfl
    carried := fun t ht => by cases Nat.eq_zero_of_le_zero ht; rfl }
def first := build hand predictedZero predictedZero_nonneg predictedZero_sum (fun _ => rfl) returnedAction
def second := build other q (X.gen.model.A_nonneg _) (X.gen.model.A_colsum _) (by simp [other, q]) lengthAction
def taskRun : TaskRun level join task actionCounts (fun _ => True) where
  passedState := fun _ => first.halt.estimate
  halt := zeroRun.halt
  predicted := zeroRun.predicted
  predicted_nonneg := zeroRun.predicted_nonneg
  predicted_sum := zeroRun.predicted_sum
  predicted_eq := zeroRun.predicted_eq
  lowerState := first.lower
  lowerState_zero := rfl
  run := fun t ht => by cases Nat.eq_zero_of_le_zero ht; exact first
  ascended := fun t ht => by cases Nat.eq_zero_of_le_zero ht; rfl
  carried := fun t ht => by cases Nat.eq_zero_of_le_zero ht; rfl
theorem received : taskRun.passedState 0 = first.halt.estimate := taskRun.ascended 0 (Nat.zero_le _)
theorem facts {x y : Trial (Finset Bool) (Fin 3) (Finset (Fin 2)) 1}
    (h : x = y) (a : ReturnStoppedReadingRun x id (fun _ => False) isReturn)
    (hr : ReturnStoppedReading.ending a = .returned ∧ a.halt.stop = 1) :
    let b := (congrArg (fun z => ReturnStoppedReadingRun z id (fun _ => False) isReturn) h).mp a
    ReturnStoppedReading.ending b = .returned ∧ b.halt.stop = 1 := by cases h; exact hr
theorem returned : ReturnStoppedReading.ending ((taskRun.run 0 (Nat.zero_le _)).run 0 (Nat.zero_le _)) = .returned ∧
    first.actionStepCount = 1 := by
  unfold ReturnStoppedReadingDeepRunWithHabit.actionStepCount
  have h := facts same.symm reachedRunZero ⟨reachedRunZero_ending, rfl⟩
  exact ⟨h.1, (Fin.sum_univ_one _).trans h.2⟩
theorem refused : ¬ (second.run 0 (Nat.zero_le _)).halt.Returned := by
  rintro ⟨t, ht, _, h⟩; change t < 1 at ht; obtain rfl : t = 0 := by omega
  change (Classical.choose turnExists).action = ∅ at h
  simp [(Classical.choose_spec turnExists).2] at h
theorem length : ReturnStoppedReading.ending (second.run 0 (Nat.zero_le _)) = .lengthReached :=
  (ReturnStoppedReading.ending_lengthReached_iff _).mpr ⟨refused, rfl⟩
theorem different : ReturnStoppedReading.ending ((taskRun.run 0 (Nat.zero_le _)).run 0 (Nat.zero_le _)) ≠
    ReturnStoppedReading.ending (second.run 0 (Nat.zero_le _)) := by rw [returned.1, length]; decide
theorem transitions : (first.lower 1).b = actionCounts.b ∧ (second.lower 1).b = actionCounts.b :=
  ⟨by funext u s t; exact add_eq_left.mpr (zero_mul _), by funext u s t; exact add_eq_left.mpr (zero_mul _)⟩
end
end DarkTower.WarMachine.ThreeLevelSituatedReturn
