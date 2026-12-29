import DarkTower.WarMachine.LifecycleHolePlanSlot

/-!
The plan stops at zero when its first-state estimate has unit mass and
is supported on the empty start. The lower test is always false, so the
only reached slot takes one step. We exhibit the A4 pass and empty return.
The start ∅ and want {true} are synthetic, not read from the plan squares.
The prediction is a point, so outcome dependence of the link is untested.
No second slot consumes the successor columns or a carried start.
-/
namespace DarkTower.WarMachine.LifecycleHoleJoinedWitness
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyPrecision
open SituatedFixtureSettlesUpper
open LifecycleHoleProductHand.Fixture
open LifecycleHolePlanSlot
open LifecycleHoleProductMessage (msg wants)
open LifecycleHoleDispatchCarry (build succ value)
open LifecycleHoleAscent (point)
open LifecycleHoleChoice (O U equal)
open LifecycleHoleAscentSupport (pass)
open LifecycleHoleFamilyRun (FamilyRun SoftLowerRun)
noncomputable section

def upperTest (b : PlanState → ℝ) := (∑ s, b s) = 1 ∧ ∀ s, s.1 ≠ ∅ → b s = 0

theorem met (ξ : ℕ → Finset Bool → ℝ) (b : PolicyTemperature) :
    upperTest (x.softStateEstimateUpTo K hK ξ b 0 0) := by
  have live (p) : ∃ a, x.softBeliefUnder K hK ξ p 0 = some a := by
    apply Option.isSome_iff_exists.mp
    apply x.softBeliefUnder_isSome_of_pos K hK ξ
    exact fun s ω => softEndKernel_pos (by norm_num : (0 : ℝ) < 1 / 10) s ω
  unfold upperTest Trial.softStateEstimateUpTo
  constructor
  · rw [Finset.sum_comm]
    have mass (p) : ∑ s, x.softSmoothedMassUpTo K ξ 0 p 0 s = 1 := by
      obtain ⟨a, ha⟩ := live p
      exact x.sum_softSmoothedMassUpTo_of_some K hK ξ 0 p 0 le_rfl ha
    simp_rw [← Finset.mul_sum, mass, mul_one]
    exact PrecisionExists.sum_toReal_posterior _ _ _ _ (fun p => x.softFreeEnergy_ne_bot K hK ξ p 0)
      (fun p => x.gFrom_ne_bot _ p 0) ⟨policy, (PrecisionExists.weightOf_ne_zero_iff _ _ _).mpr
        ⟨policy_habit_pos.ne', freeEnergy_zero_ne_top ξ, g_zero_ne_top ξ⟩⟩
  · intro s hs
    apply Finset.sum_eq_zero
    intro p _
    obtain ⟨a, ha⟩ := live p
    have hz : x.gen.model.q₀ s = 0 := by
      change (if s.1 = ∅ ∧ _ then _ else 0) = 0
      simp [hs]
    rw [x.softSmoothedMassUpTo_self_of_some K hK ξ p 0 s ha, (x.softBeliefUnder_eq_fwd K hK ξ p 0 a ha).2]
    simp [Trial.softFwd, Smoothing.fwd, hz]

def halt (ξ : ℕ → Finset Bool → ℝ) := x.stoppedZero K hK ξ upperTest (settledZero ξ)
  (settledZero_spec ξ) (met ξ _)

variable (β : PolicyTemperature) (i : U) (hi : i = some true ∨ i = none)
abbrev builder := build q equal β
theorem initialBuild : builder β d = base β := rfl
abbrev Joined (L : LifecycleHolePlanSlot.Link) :=
  FamilyRun join L x d (builder β) (fun _ => False) upperTest
    (fun c {_} r => msg ∅ wants c r) (fun c {_} r => succ c r)

def slot : SoftLowerRun (lower β (single i)) (fun _ => False) :=
  Classical.choose (reached β i hi)
theorem slotSpec : let r := slot β i hi
    r.ξ = input i ∧ r.halt.stop = 1 ∧ (∃ h : 0 < r.halt.stop, (r.halt.turn 0 h).action = i) ∧
    msg ∅ wants d r = point (wants i) ∧ effects β i _ r :=
  Classical.choose_spec (reached β i hi)

-- Only slot zero is read. Repeat its message and prediction, and retain its successor.
def messages (_ : ℕ) := msg ∅ wants d (slot β i hi)
def columns : ℕ → LifecycleHoleDispatchCarry.D
  | 0 => d
  | _ + 1 => succ d (slot β i hi)

def joined : Joined β (single i) where
  passed := messages β i hi
  halt := halt (messages β i hi)
  predicted := fun _ => P₀
  predicted_nonneg := fun _ => positive
  predicted_sum := fun _ => normalized
  predicted_eq := by
    intro t ht out _ o
    have hz : t = 0 := Nat.eq_zero_of_le_zero ht
    subst t
    exact congrFun (predicted (messages β i hi) out).symm o
  lower := columns β i hi
  lower_zero := rfl
  run := by
    intro t ht
    have hz : t = 0 := Nat.eq_zero_of_le_zero ht
    subst t
    exact slot β i hi
  ascended := by
    intro t ht
    have hz : t = 0 := Nat.eq_zero_of_le_zero ht
    subst t
    rfl
  carried := by
    intro t ht
    have hz : t = 0 := Nat.eq_zero_of_le_zero ht
    subst t
    rfl

def attempt : Joined β attemptLink := joined β (some true) (.inl rfl)
def forced : Joined β returnLink := joined β none (.inr rfl)

theorem steps : (joined β i hi).actionStepCount = 1 := by
  change (∑ _ : Fin 1, (slot β i hi).halt.stop) = 1
  rw [Fin.sum_univ_one]
  exact (slotSpec β i hi).2.1

set_option maxRecDepth 4096 in
theorem atZero : (joined β i hi).run 0 (Nat.zero_le _) = slot β i hi := rfl

set_option maxRecDepth 4096 in
theorem reachedZero :
    let j := joined β i hi
    let r := j.run 0 (Nat.zero_le _)
    j.halt.stop = 0 ∧ j.predicted 0 = P₀ ∧ r.ξ = input i ∧ r.halt.stop = 1 ∧
      (∃ h : 0 < r.halt.stop, (r.halt.turn 0 h).action = i) ∧
      j.passed 0 = point (wants i) ∧ effects β i _ r :=
  by
    dsimp only
    rw [atZero]
    exact ⟨rfl, rfl, slotSpec β i hi⟩

set_option maxRecDepth 4096 in
theorem attemptFacts :
    let j := attempt β
    let r := j.run 0 (Nat.zero_le _)
    j.actionStepCount = 1 ∧ j.passed 0 = point {true} ∧
    r.ξ = LifecycleHoleAscentNothing.stream pass ∧ r.halt.stop = 1 ∧
    (∃ h : 0 < r.halt.stop, (r.halt.turn 0 h).action = some true) ∧
    (∀ v z, (j.lower 1).1 v z = d.1 v z + if z = pass ∧ v = some true then 1 else 0) ∧
    ∀ v, value β (j.lower 1) v = if v = some true then 11/25 else 11/23 := by
  obtain ⟨_, _, hξ, hs, ha, hp, ef⟩ := reachedZero β (some true) (.inl rfl)
  exact ⟨steps β _ _, hp, hξ, hs, ha, ef.2⟩

set_option maxRecDepth 4096 in
theorem returnFacts :
    let j := forced β
    let r := j.run 0 (Nat.zero_le _)
    j.actionStepCount = 1 ∧ j.passed 0 = point ∅ ∧ j.lower 1 = d ∧
    r.ξ = (fun _ _ => 0) ∧ r.halt.stop = 1 ∧ (∃ h : 0 < r.halt.stop, (r.halt.turn 0 h).action = none) := by
  obtain ⟨_, _, hξ, hs, ha, hp, ef⟩ := reachedZero β none (.inr rfl)
  exact ⟨steps β _ _, hp, ef, hξ, hs, ha⟩
