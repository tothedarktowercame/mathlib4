import DarkTower.WarMachine.LifecycleHoleChoice
import DarkTower.WarMachine.SituatedBuildRun

/-!
# What the plan hands to the hole trial

We do not claim that own-start is the right join for the War Machine.
Claude-67's reading (2026-12-29) is that the hole trial's state is an observation
cell, which the plan's predicted outcome says nothing about. The context facts
in the plan's start reach layer 3 through the mission rows at the same pin
(LifecyclePlanBoundary.StartsFrom), independently of the join.
-/

namespace DarkTower.WarMachine.LifecycleHoleStartHand
open DarkTower.AIF PolicyPrecision
open LifecycleHoleChoice (O U unit trial bel exactG risk forecast high low equal)
open LifecycleHoleAttemptModel (Claim returning)
open LifecycleHoleCandidates (Handed)
open LifecycleHoleCandidates.Examples (Index)
open LifecycleHoleCandidates.Examples.Index
noncomputable section

variable {X S : Type} [Fintype X]

/-- Retain the lower first-state belief. The identity up map and constant
unit kernel satisfy the join laws and are unused in this descent. -/
def ownStart : Join X O S O where
  descend := fun _ q => q
  descend_nonneg := fun _ _ _ h => h
  descend_sum := fun _ _ _ h => h
  up := id
  kernel := fun _ _ _ => 1
  kernel_nonneg := fun _ _ _ _ => zero_le_one

variable (a b : Claim) (E : Handed Index) (β : PolicyTemperature)
  (LE : HabitLink X (Policy U 1)) (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hs : ∑ x, P x = 1)

/-- The two installations of lowerTrialWithHandedHabit on the existing hole trial. -/
def install (J : Join X O S O) : Trial O O U 1 :=
  let t := trial a b E β
  let hand := J.hand P hP hs (initialBeliefAsBelief t.gen.model)
  (t.withInitial hand.first.p hand.first.nonneg hand.first.sum_one).withHabit (LE.descend P hP)

theorem handed :
    install a b E β LE P hP hs (ownStart (S := S)) =
      (trial a b E β).withHabit (LE.descend P hP) := rfl

theorem fields :
    let t := install a b E β LE P hP hs (ownStart (S := S))
    t.gen.model.q₀ = (trial a b E β).gen.model.q₀ ∧ t.gen.E = LE.descend P hP :=
  ⟨rfl, rfl⟩

/-- Reindex the three one-step policies by their units. Other square sets
have no corresponding policy in this trial and receive zero weight. -/
def asHanded (H : Habit (Policy U 1)) : Handed Index where
  weight p :=
    if p 0 = {four} then H.weight (fun _ => some true)
    else if p 0 = {nine} then H.weight (fun _ => some false)
    else if p 0 = ∅ then H.weight (fun _ => none)
    else 0
  nonneg := by intro p; split_ifs <;> first | exact H.nonneg _ | exact le_rfl

theorem reindexed (H : Habit (Policy U 1)) :
    (trial a b (asHanded H) β).gen.E = H := by
  have hw : (trial a b (asHanded H) β).gen.E.weight = H.weight := by
    funext p
    have hp : p = fun _ => p 0 := by funext i; fin_cases i; rfl
    change (asHanded H).weight (fun _ => unit (p 0)) = H.weight p
    rw [hp]
    rcases p 0 with (_|(_|_)) <;> simp [asHanded, unit]
  cases H
  generalize (trial a b _ β).gen.E = h at hw ⊢
  cases h
  cases hw
  rfl

theorem trialEquality :
    install a b E β LE P hP hs (ownStart (S := S)) =
      trial a b (asHanded (LE.descend P hP)) β := by
  rw [handed]
  conv_lhs => rw [← reindexed a b β (LE.descend P hP)]
  rfl

theorem scoreUnchangedByStart (p : Policy U 1) :
    let t := install a b E β LE P hP hs (ownStart (S := S))
    let E' := asHanded (LE.descend P hP)
    let g := (trial a b E' β).gFrom (bel a b E' β) p 0
    t.gFrom (t.softBeliefUnder (fun _ (_ : Unit) => 1) (fun _ _ => zero_le_one)
      (fun _ _ => 1)) p 0 = g ∧ g = ↑(risk (forecast a b (p 0))) := by
  dsimp only
  rw [trialEquality]
  exact ⟨rfl, exactG _ _ _ _ p⟩

/-- A point prediction on true selects the A9-biased habit. -/
def link : HabitLink Bool (Policy U 1) where
  toPolicy x p := if x ∧ p 0 = some false then 2 else 1
  nonneg := by intros; split <;> norm_num

def point (x : Bool) : ℝ := if x = true then 1 else 0
theorem pointNonneg (x : Bool) : 0 ≤ point x := by unfold point; split <;> norm_num
theorem pointSum : ∑ x, point x = 1 := by simp [point]

def exampleTrial (J : Join Bool O Bool O) :=
  install high low equal ⟨1, one_pos⟩ link point pointNonneg pointSum J

theorem exampleHand :
    let t := exampleTrial ownStart
    t.gen.model.q₀ = returning.predicted.p ∧
      ∀ p : Policy U 1, t.gen.E.weight p = if p 0 = some false then 2 else 1 := by
  refine ⟨rfl, fun p => ?_⟩
  change (link.descend point pointNonneg).weight p = _
  exact (HabitLink.descend_point link true p).trans (by simp [link])

/-- A lawful alternative starts at the passing/low cell regardless of either input. -/
def fixedStart : Join Bool O Bool O :=
  { ownStart with
    descend := fun _ _ o => if o = (some .passingWitness, .low) then 1 else 0
    descend_nonneg := fun _ _ _ _ _ => ite_nonneg zero_le_one le_rfl
    descend_sum := fun _ _ _ _ => by simp }

theorem control :
    (exampleTrial fixedStart).gen.model.q₀ ≠ (trial high low equal ⟨1, one_pos⟩).gen.model.q₀ := by
  intro h
  have cell := congrFun h (none, .low)
  change (0 : ℝ) = 1 at cell
  exact zero_ne_one cell

end
end DarkTower.WarMachine.LifecycleHoleStartHand
