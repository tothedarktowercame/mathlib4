import DarkTower.AIF.LastEstimateDistribution
import DarkTower.WarMachine.LifecycleHoleDispatchCarry

/-!
The enacted unit supplies the want for projecting the last cell marginal.
A zero stop or a return with unit mass reports the start. A checked pass
adds the want, while a mismatch or missing verdict leaves the start alone.
The start is fixed here. Several plan slots need it in the carried value.
No joined run is constructed.
-/
namespace DarkTower.WarMachine.LifecycleHoleProductMessage
open DarkTower.AIF PolicyPrecision LifecycleHoleAscent
open LifecycleHoleFamilyRun (SoftLowerRun install)
open LifecycleHoleChoice (O U)
open LifecycleHoleAscentNothing (stream)
open LifecycleHoleSoftStop (one returned action)
open LifecycleHoleCellNovelty (learnTrial forecast)
open LifecycleHoleDispatchCarry (slot checked table)
open LifecycleHoleProductHand.Fixture
noncomputable section

variable {V : Type} [DecidableEq V] (s : Finset V) (w : U → Finset V)
  {x : Trial (U × O) O U 1} {test : (U × O → ℝ) → Prop} (r : SoftLowerRun x test)
def marginal (z : O) := ∑ v, r.halt.lastEstimate (v, z)
def msg (s : Finset V) (w : U → Finset V) (_ : LifecycleHoleDispatchCarry.D)
    {x : Trial (U × O) O U 1} {test : (U × O → ℝ) → Prop} (r : SoftLowerRun x test) : Finset V → ℝ :=
  if h : 0 < r.halt.stop then holeUp s (w (r.halt.turn 0 h).action) (marginal r) else point s

variable (d : LifecycleHoleDispatchCarry.D)
theorem stopped (h : r.halt.stop = 0) : msg s w d r = point s := by simp [msg, h]

variable (h : 0 < r.halt.stop) {u : U} (hu : (r.halt.turn 0 h).action = u)
include h hu
theorem enacted (o : O) (ho : marginal r = point o) :
    msg s w d r = point (dest s (w u) o) := by rw [msg, dif_pos h, hu, ho, pointUp]

theorem onReturn (hw : w none = ∅) (hr : u = none) (hs : ∑ z, r.halt.lastEstimate z = 1) :
    msg s w d r = point s := by
  rw [msg, dif_pos h, hu, hr, hw]
  apply returnPoint; rw [Fintype.sum_prod_type, Finset.sum_comm] at hs; exact hs

theorem readReturn (hw : w none = ∅) (hr : u = none) (k : LifecycleTurn.CostBucket)
    (ho : marginal r = point (none, k)) : msg s w d r = point s := by
  rw [enacted s w r d h hu _ ho, hr, hw]; simp [dest]

omit h hu in
theorem lawful [Fintype V] (hs : 0 < r.halt.stop → ∑ z, r.halt.lastEstimate z = 1) :
    (∀ v, 0 ≤ msg s w d r v) ∧ ∑ v, msg s w d r v = 1 := by
  unfold msg
  split
  · rename_i h; specialize hs h
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hs
    exact laws _ _ (fun z => Finset.sum_nonneg fun v _ => r.halt.lastEstimate_nonneg _) hs
  · simp [point]; exact fun _ => ite_nonneg zero_le_one le_rfl

variable (a : U → O → ℝ) (ha : ∀ i z, 0 < a i z) (q : Belief O)
  (E : LifecycleHoleCandidates.Handed LifecycleHoleCandidates.Examples.Index) (β : PolicyTemperature)
local notation "T₀" => learnTrial a ha q E β
variable (he : ∃ p, 0 < (learnTrial a ha q E β).gen.E.weight p)
open LifecycleHoleCellNoveltyAscent (cellMarginal)
omit h hu
include he
theorem attempt (o : O) (hn : ∀ n z, 0 ≤ stream o n z) (i : U)
    (hi : ∀ p, 0 < (T₀).gen.E.weight p → p 0 = i) :
    msg s w d (one a ha q E β (stream o) rfl he hn) = point (dest s (w i) o) := by
  apply enacted _ _ _ _ Nat.one_pos (action a ha q E β _ rfl he hn i hi)
  exact cellMarginal a ha q E β o he

theorem forced (hw : w none = ∅) (hi : ∀ p, 0 < (T₀).gen.E.weight p → p 0 = none) :
    let run := one a ha q E β (fun _ _ => 0) rfl he (fun _ _ => le_rfl)
    marginal run = (forecast a ha none).p ∧ msg s w d run = point s := by
  dsimp only
  have m : marginal (one a ha q E β (fun _ _ => 0) rfl he (fun _ _ => le_rfl)) = (forecast a ha none).p := by
    funext z; unfold marginal
    simp [returned a ha q E β (fun _ _ => 0) rfl he rfl (fun _ _ => le_rfl) hi]
  refine ⟨m, ?_⟩
  rw [msg, dif_pos (show 0 < (one a ha q E β (fun _ _ => 0) rfl he (fun _ _ => le_rfl)).halt.stop from Nat.one_pos),
    action a ha q E β _ rfl he _ none hi, hw, m]
  exact returnPoint _ (forecast a ha none).sum_one

omit he
theorem control (w₀ : Finset V) (hm : ¬ w₀ ⊆ s) :
    holeUp s w₀ (LifecycleHoleStartRisk.forecast none).predicted.p (s ∪ w₀) = 1/23 := by
  have ne : s ∪ w₀ ≠ s := fun h => hm (Finset.union_eq_left.mp h)
  rw [holeUp, Fintype.sum_prod_type]
  norm_num [dest, point, ne, LifecycleHoleStartRisk.cells, show Fintype.card LifecycleTurn.CostBucket = 4 by decide]

def wants (i : U) : Finset Bool := if i = some true then {true} else ∅
abbrev installed (β : PolicyTemperature) (i : U) := install join (single i) (base β) prediction nonneg sum
theorem slotMass (i : U) (t : SoftLowerRun (installed β i) (fun _ => False))
    (hs : t.halt.stop = 1)
    (live : ∀ p, ∃ b, (installed β i).softBeliefUnder (installed β i).gen.model.A
      (installed β i).gen.model.A_nonneg t.ξ p 1 = some b) :
    ∑ z, t.halt.lastEstimate z = 1 := by
  let y := installed β i
  have hp : 0 < y.gen.E.weight (fun _ => i) := by simp [y, installed, weight]
  apply t.halt.sum_lastEstimate_of_posterior_normalized
  · rw [hs]; obtain ⟨b, hb⟩ := live (fun _ => i)
    exact PrecisionExists.sum_toReal_posterior _ _ _ _ (fun j => y.softFreeEnergy_ne_bot _ _ _ j 1)
      (fun j => y.gFrom_ne_bot _ j 1) ⟨_, (PrecisionExists.weightOf_ne_zero_iff _ _ _).mpr
        ⟨hp.ne', y.softFreeEnergy_ne_top_of_some _ _ _ _ _ hb, by simp [Trial.gFrom, hb]⟩⟩
  · rw [hs]; exact fun p _ => live p

theorem fixture (i : U) (hi : i = some true ∨ i = none) :
    let ξ : ℕ → O → ℝ := if i = none then fun _ _ => 0 else stream LifecycleHoleAscentSupport.pass
    ∃ t : SoftLowerRun (installed β i) (fun _ => False),
      t.ξ = ξ ∧ t.halt.stop = 1 ∧ msg ∅ wants (table seed) t = point (wants i) ∧
      (∀ v, 0 ≤ msg ∅ wants (table seed) t v) ∧ ∑ v, msg ∅ wants (table seed) t v = 1 := by
  intro ξ
  have hn : ∀ n z, 0 ≤ ξ n z := by
    unfold ξ; split
    · exact fun _ _ => le_rfl
    · exact (checked β LifecycleHoleAscentSupport.pass).nonneg
  obtain ⟨t, ht, hs, h, ha⟩ := slot β i ξ (by unfold ξ; split <;> rfl) hn
  let y := installed β i
  let b := learnTrial (table seed).1 (table seed).2 (LifecycleHoleStartRisk.forecast none).predicted
      (LifecycleHoleStartHand.asHanded ((single i).descend prediction nonneg)) β
  have eq : y = b := LifecycleHoleProductHand.trialEquality _ _ _ _ _ _ _ _ _ _ _
  have live (p) : ∃ b, y.softBeliefUnder y.gen.model.A y.gen.model.A_nonneg t.ξ p 1 = some b := by
    rw [ht, eq]
    unfold ξ b; split
    · have h := (LifecycleHoleSoftStop.first (table seed).1 (table seed).2 (LifecycleHoleStartRisk.forecast none).predicted
        (LifecycleHoleStartHand.asHanded ((single i).descend prediction nonneg)) β (fun _ _ => 0) rfl p).1
      rw [Trial.softBeliefUnder_succ _ _ _ _ _ _ h, ← Option.ne_none_iff_exists',
        Ne, ← Option.map_eq_none_iff (f := fun b : Belief (U × O) => b.p), softBayes_p, softUpdate]
      simp only [softEvidence, softLikelihood, Real.rpow_zero, Finset.prod_const_one, one_mul]
      rw [ExactBeliefTrajectory.predictedState_sum _ _ (b.gen.model.B_rowsum (b.actionAt p 0)) (initialBeliefAsBelief b.gen.model).sum_one]
      simp
    · exact (LifecycleHoleCellNoveltyAscent.read _ _ _ _ _ _ _).1
  have mass := slotMass β i t hs live
  refine ⟨t, ht, hs, ?_, lawful _ _ _ _ (fun _ => mass)⟩
  rcases hi with rfl|rfl
  · let o := LifecycleHoleAscentSupport.pass
    apply enacted _ _ _ _ h ha o
    have mp (z : O) (hz : z ≠ o) : marginal t z = 0 := by
      unfold marginal Trial.StoppedReading.lastEstimate Trial.softStateEstimateUpTo; rw [hs]
      apply Finset.sum_eq_zero
      intro v _; apply Finset.sum_eq_zero
      intro p _; apply mul_eq_zero_of_right
      change y.softSmoothedMass y.gen.model.A t.ξ p 1 (v,z) = 0
      rw [ht]; change y.softSmoothedMass y.gen.model.A (stream o) p 1 (v,z) = 0
      rw [eq]; unfold b; rw [LifecycleHoleCellNoveltyAscent.mass]; simp [point, hz]
    funext z; by_cases hz : z = o
    · rw [Fintype.sum_prod_type, Finset.sum_comm] at mass
      change ∑ z, marginal t z = 1 at mass
      rw [Finset.sum_eq_single_of_mem o (Finset.mem_univ _)
        (fun z _ ne => mp z ne)] at mass
      simp [hz, point, mass]
    · simp [mp z hz, point, hz]
  · exact onReturn _ _ _ _ h ha rfl rfl mass
