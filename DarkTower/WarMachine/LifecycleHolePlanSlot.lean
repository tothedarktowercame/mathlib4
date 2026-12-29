import DarkTower.WarMachine.LifecycleHoleProductMessage
import DarkTower.AIF.PredictedOutcomeZero

/-!
The plan's first prediction is a point: all supported hidden states expose
the empty snapshot with neither verdict due. We install that prediction and
check the first lower run for each single-unit link. The start ∅ and want
{true} are synthetic, not read from squares. No second slot carries the
start or counts here, and no joined record is inhabited.
-/
namespace DarkTower.WarMachine.LifecycleHolePlanSlot
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyPrecision
open SituatedFixtureSettlesUpper (x K hK)
open LifecycleHoleProductHand.Fixture
open LifecycleHoleFamilyRun (SoftLowerRun install)
open LifecycleHoleChoice (O U equal)
open LifecycleHoleAscent (point)
open LifecycleHoleAscentNothing (stream)
open LifecycleHoleAscentSupport (pass)
open LifecycleHoleProductMessage (msg marginal wants)
open LifecycleHoleDispatchCarry (table succ value)
noncomputable section

def P₀ (o : PlanOutcome) := ∑ s, x.gen.model.A s o * x.gen.model.q₀ s
theorem predicted (ξ : ℕ → Finset Bool → ℝ) (out : Fin 1 → TurnOutput (Move (Fin 2) (Fin 2))) :
    x.predictedOutcomeAt K hK ξ out 0 = P₀ := funext (x.predictedOutcomeAt_zero_eq K hK ξ out)
theorem positive (o : PlanOutcome) : 0 ≤ P₀ o :=
  x.predictedOutcomeAt_zero_nonneg K hK (fun _ _ => 0) (fun _ => ⟨x.betaPrior, .handOver⟩) o
theorem normalized : ∑ o, P₀ o = 1 :=
  x.predictedOutcomeAt_zero_sum K hK (fun _ _ => 0) (fun _ => ⟨x.betaPrior, .handOver⟩)

theorem certain : P₀ = prediction := by
  funext o
  have row (s : PlanState) : x.gen.model.A s o * x.gen.model.q₀ s = prediction o * x.gen.model.q₀ s := by
    by_cases h : x.gen.model.q₀ s = 0
    · simp [h]
    have hs := Readers.situatedReadersFixture.situatedOpenModel_q₀_start EndPrediction.uniformFixture ∅
      SituatedFixtureSettlesUpper.hiddenMass SituatedFixtureSettlesUpper.hiddenMass_nonneg
      SituatedFixtureSettlesUpper.hiddenMass_sum (lt_of_le_of_ne (x.gen.model.q₀_nonneg s) (Ne.symm h))
    change Readers.situatedReadersFixture.situatedOpenA s o * _ = _
    rcases o with ⟨p, v, t⟩
    cases v <;> cases t <;> simp [Readers.situatedOpenA, hs.1, hs.2, Readers.fitA, Readers.reviewA,
      start, noneDueMass, prediction, initial]
  simp only [P₀, row, ← Finset.mul_sum, x.gen.model.q₀_sum, mul_one]

abbrev Link := HabitLink PlanOutcome (Policy U 1)
variable (β : PolicyTemperature) (L : Link)
abbrev lower := install join L (base β) P₀ positive normalized
def weights (t : Trial (U × O) O U 1) :=
  let e := t.gen.E.weight
  (e (fun _ => some true), e (fun _ => some false), e (fun _ => none))

theorem singleWeights :
    weights (lower β attemptLink) = (1, 0, 0) ∧ weights (lower β returnLink) = (0, 0, 1) := by
  simp [weights, lower, attemptLink, returnLink, weight]

abbrev d := table seed
abbrev q := (LifecycleHoleStartRisk.forecast none).predicted
abbrev E := LifecycleHoleStartHand.asHanded (L.descend P₀ positive)
abbrev trial := LifecycleHoleCellNovelty.learnTrial d.1 d.2 q (E L) β
theorem installed : lower β L = trial β L := LifecycleHoleProductHand.trialEquality _ _ _ _ _ _ _ _ _ _ _
theorem support (i : U) (p : Policy U 1) :
    (trial β (single i)).gen.E.weight p = if p 0 = i then 1 else 0 := by
  rw [← installed]; exact weight β i P₀ positive normalized p

def input (i : U) : ℕ → O → ℝ := if i = none then fun _ _ => 0 else stream pass
theorem inputPos (i : U) (n : ℕ) (z : O) : 0 ≤ input i n z := by
  unfold input; split
  · exact le_rfl
  · unfold stream; split
    · exact le_rfl
    · exact ite_nonneg zero_le_one le_rfl

def run (i : U) : SoftLowerRun (trial β (single i)) (fun _ => False) :=
  LifecycleHoleSoftStop.one d.1 d.2 q (E (single i)) β (input i) (by unfold input; split <;> rfl)
    ⟨fun _ => i, by rw [support]; simp⟩ (inputPos i)

theorem chosen (i : U) : ((run β i).halt.turn 0 Nat.one_pos).action = i := by
  apply LifecycleHoleSoftStop.action
  intro p hp; rw [support] at hp; by_contra ne; simp [ne] at hp

theorem novelty {t : Trial (U × O) O U 1} (r : SoftLowerRun t (fun _ => False))
    (h : 0 < r.halt.stop) (ho : r.ξ 1 = point pass) (v : U) : value β (succ d r) v =
    if v = (r.halt.turn 0 h).action then 11/25 else 11/23 := by
  have t := LifecycleHoleDispatchCarry.total d r h rfl ho v
  have h : ∑ o, d.1 v o = 23/2 := by
    change ∑ o, LifecycleHoleStartCounts.floored 10 (1/8) (LifecycleHoleStartRisk.source
      LifecycleHoleChoice.high LifecycleHoleChoice.low v) o = _
    rw [LifecycleHoleStartCounts.floorTotal]; norm_num
  dsimp only [value, LifecycleHoleDispatchCarry.build]
  rw [LifecycleHoleCellNovelty.novelty, t, h]; split <;> norm_num

def Reached (t : Trial (U × O) O U 1) (i : U) (effect : SoftLowerRun t (fun _ => False) → Prop) :=
  ∃ r : SoftLowerRun t (fun _ => False), r.ξ = input i ∧ r.halt.stop = 1 ∧
    (∃ h : 0 < r.halt.stop, (r.halt.turn 0 h).action = i) ∧ msg ∅ wants d r = point (wants i) ∧ effect r

def effects (i : U) (t : Trial (U × O) O U 1) (r : SoftLowerRun t (fun _ => False)) :=
      if i = none then succ d r = d else
      marginal r = point pass ∧ (∀ v z, (succ d r).1 v z = d.1 v z + if z = pass ∧ v = i then 1 else 0) ∧
      ∀ v, value β (succ d r) v = if v = i then 11/25 else 11/23

theorem reached (i : U) (hi : i = some true ∨ i = none) :
    Reached (lower β (single i)) i (effects β i _) := by
  rw [installed]
  have he : ∃ p, 0 < (trial β (single i)).gen.E.weight p := ⟨fun _ => i, by rw [support]; simp⟩
  have only (p) (hp : 0 < (trial β (single i)).gen.E.weight p) : p 0 = i := by
    rw [support] at hp; by_contra ne; simp [ne] at hp
  refine ⟨run β i, rfl, rfl, ⟨Nat.one_pos, chosen β i⟩, ?_, ?_⟩
  · rcases hi with rfl|rfl
    · exact LifecycleHoleProductMessage.attempt ∅ wants d d.1 d.2 q _ β he pass (inputPos (some true)) _ only
    · exact (LifecycleHoleProductMessage.forced ∅ wants d d.1 d.2 q _ β he rfl only).2
  · rcases hi with rfl|rfl
    · unfold effects; rw [if_neg (by simp)]
      exact ⟨LifecycleHoleCellNoveltyAscent.cellMarginal d.1 d.2 q _ β pass he,
        LifecycleHoleDispatchCarry.entry d (run β (some true)) Nat.one_pos (chosen β _) (o := pass) rfl,
        fun v => by rw [novelty β _ Nat.one_pos rfl, chosen]⟩
    · exact LifecycleHoleDispatchCarry.empty d (run β none) rfl

theorem attemptSlot : Reached (lower β attemptLink) (some true) (effects β (some true) _) :=
  reached β _ (.inl rfl)
theorem returnSlot : Reached (lower β returnLink) none (effects β none _) := reached β _ (.inr rfl)

def mixed : Link where
  toPolicy := fun o p => if p 0 = none ∨ (o = initial ∧ p 0 = some true) then 1 else 0
  nonneg := fun _ _ => ite_nonneg zero_le_one le_rfl

theorem mixedWeights : weights (lower β mixed) = (1, 0, 1) := by
  have hw (p : Policy U 1) : (lower β mixed).gen.E.weight p = mixed.toPolicy initial p := by
    rw [lower, install, Trial.withHabit_E]
    simp [HabitLink.descend, certain, prediction]
  simp only [weights, hw]; simp [mixed]

theorem conditional :
    ∃ r : SoftLowerRun (lower β mixed) (fun _ => False),
      r.ξ = stream pass ∧ r.halt.stop = 1 ∧ marginal r = point pass ∧
      ∀ h : 0 < r.halt.stop, let i := (r.halt.turn 0 h).action
        msg ∅ wants d r = point (wants i) ∧
        (∀ v z, (succ d r).1 v z = d.1 v z + if z = pass ∧ v = i then 1 else 0) ∧
        ∀ v, value β (succ d r) v = if v = i then 11/25 else 11/23 := by
  rw [installed]
  have he : ∃ p, 0 < (trial β mixed).gen.E.weight p := by
    rw [← installed]
    refine ⟨fun _ => none, ?_⟩
    rw [lower, install, Trial.withHabit_E]
    simp [HabitLink.descend, mixed, normalized]
  let r := LifecycleHoleSoftStop.one d.1 d.2 q (E mixed) β (stream pass) rfl he (inputPos (some true))
  have m : marginal r = point LifecycleHoleAscentSupport.pass := LifecycleHoleCellNoveltyAscent.cellMarginal d.1 d.2 q _ β pass he
  refine ⟨r, rfl, rfl, m, fun h => ⟨?_, ?_, novelty β r h rfl⟩⟩
  · rw [LifecycleHoleProductMessage.enacted _ _ _ _ h rfl _ m]; simp [LifecycleHoleAscent.dest, LifecycleHoleAscentSupport.pass]
  · exact LifecycleHoleDispatchCarry.entry d r h rfl (o := pass) rfl
