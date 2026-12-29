import DarkTower.WarMachine.LifecycleHoleFamilyRun
import DarkTower.WarMachine.LifecycleHoleCellNovelty
import DarkTower.WarMachine.SituatedFixtureSettlesUpper

/-!
For positive hole counts and a probability prediction, the lower trial keeps
its first belief and receives the descended habit. The plan reads finishes
through its existing kernel. The two fixture links illustrate a single
supported attempt and a return-only habit. No stop, carry, message or run
is constructed here.
-/
namespace DarkTower.WarMachine.LifecycleHoleProductHand
open DarkTower.AIF DarkTower.AIF.CascadeBuild PolicyPrecision
open LifecycleHoleFamilyRun (install)
open LifecycleHoleCellNovelty (learnTrial forecast)
open LifecycleHoleStartHand (asHanded)
open LifecycleHoleChoice (O U high low equal)
open LifecycleHoleCandidates (Handed)
open LifecycleHoleCandidates.Examples (Index)
noncomputable section

variable {V I J X : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype X]

/-- FamilyRun reads its supplied message, so the unused up map is a fixed point at ∅. -/
def productJoin (leak : ℝ) (hl : 0 < leak) :
    Join (SituatedOpenOutcome V I J) (U × O) (SituatedBuildState V I J X) (Finset V) :=
  let plan := situatedJoin (V := V) (I := I) (J := J) (X := X) leak hl
  { descend := fun _ q => q
    descend_nonneg := fun _ _ _ h => h
    descend_sum := fun _ _ _ h => h
    up := fun _ z => if z = ∅ then 1 else 0
    kernel := plan.kernel
    kernel_nonneg := plan.kernel_nonneg }

variable (leak : ℝ) (hl : 0 < leak)
  (a : U → O → ℝ) (ha : ∀ u o, 0 < a u o) (q : Belief O) (E : Handed Index) (β : PolicyTemperature)
  (LE : HabitLink (SituatedOpenOutcome V I J) (Policy U 1))
  (P : SituatedOpenOutcome V I J → ℝ) (hP : ∀ o, 0 ≤ P o) (hs : ∑ o, P o = 1)

local notation "T₀" => learnTrial a ha q E β
local notation "J₀" => productJoin (X := X) leak hl

theorem kernelEq :
    (productJoin (V := V) (I := I) (J := J) (X := X) leak hl).kernel =
      (situatedJoin leak hl).kernel := rfl

theorem handed : install J₀ LE T₀ P hP hs = (T₀).withHabit (LE.descend P hP) := rfl

theorem fields :
    let t := install J₀ LE T₀ P hP hs
    t.gen.model.q₀ = (T₀).gen.model.q₀ ∧
    (∀ s, t.gen.model.q₀ s = if s.1 = none then q.p s.2 else 0) ∧
    t.gen.model.A = (T₀).gen.model.A ∧ t.gen.model.B = (T₀).gen.model.B ∧
    t.gen.C = (T₀).gen.C ∧ t.novelty = (T₀).novelty ∧ t.gen.E = LE.descend P hP :=
  ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem reindexed (H : Habit (Policy U 1)) :
    (learnTrial a ha q (asHanded H) β).gen.E = H :=
  LifecycleHoleStartHand.reindexed high low β H

theorem trialEquality :
    install J₀ LE T₀ P hP hs = learnTrial a ha q (asHanded (LE.descend P hP)) β := by
  rw [handed]
  conv_lhs => rw [← reindexed a ha q β (LE.descend P hP)]
  rfl

namespace Fixture
abbrev PlanOutcome := SituatedOpenOutcome Bool (Fin 2) (Fin 2)
abbrev PlanState := SituatedBuildState Bool (Fin 2) (Fin 2) Bool
abbrev join : Join PlanOutcome (U × O) PlanState (Finset Bool) :=
  productJoin (1/10) (by norm_num)

theorem readsFinish : join.kernel SituatedFixtureSettlesUpper.x.gen.model.A =
    SituatedFixtureSettlesUpper.K := rfl

/-- Fixture links give weight one to a single unit at every upper outcome. -/
def single (u : U) : HabitLink PlanOutcome (Policy U 1) where
  toPolicy _ p := if p 0 = u then 1 else 0
  nonneg _ _ := ite_nonneg zero_le_one le_rfl

def attemptLink := single (some true)
def returnLink := single none

def initial : PlanOutcome := ((∅, start), none, none)
def prediction (o : PlanOutcome) : ℝ := if o = initial then 1 else 0
theorem nonneg (o : PlanOutcome) : 0 ≤ prediction o := ite_nonneg zero_le_one le_rfl
theorem sum : ∑ o, prediction o = 1 := by simp [prediction]

def seed := LifecycleHoleStartRisk.counts high low
def base (β : PolicyTemperature) :=
  learnTrial (fun u o => seed.a.conc o u) (fun u o => seed.a.pos o u)
    (LifecycleHoleStartRisk.forecast none).predicted equal β

theorem weight (β : PolicyTemperature) (u : U) (P : PlanOutcome → ℝ)
    (hP : ∀ o, 0 ≤ P o) (hs : ∑ o, P o = 1) (p : Policy U 1) :
    (install join (single u) (base β) P hP hs).gen.E.weight p = if p 0 = u then 1 else 0 := by
  unfold install
  rw [Trial.withHabit_E]
  simp only [HabitLink.descend, single]
  rw [← Finset.mul_sum, hs, mul_one]

theorem pointWeights (β : PolicyTemperature) :
    let a := (install join attemptLink (base β) prediction nonneg sum).gen.E.weight
    let r := (install join returnLink (base β) prediction nonneg sum).gen.E.weight
    (a (fun _ => some true), a (fun _ => some false), a (fun _ => none)) = (1, 0, 0) ∧
    (r (fun _ => some true), r (fun _ => some false), r (fun _ => none)) = (0, 0, 1) := by
  simp [attemptLink, returnLink, weight]

end Fixture
end
end DarkTower.WarMachine.LifecycleHoleProductHand
