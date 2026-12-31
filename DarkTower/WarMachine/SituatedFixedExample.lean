import DarkTower.WarMachine.SituatedFixedScores
import DarkTower.WarMachine.SituatedFixedBuildHabit
import DarkTower.WarMachine.SituatedPlanPreferenceDecides

/-!
# Fixed context from square selection to the policy posterior

At one pin, Fixed and the check that cited spans outside V are held allow
the reduction to preserve the built habit, lifted beliefs, F and posterior.
The full G gains a common offset for each remaining step. This comparison
uses one trial at that pin with the same readers, hidden prior, base habit,
temperature and horizons. The example computes the offsets explicitly.
-/

namespace DarkTower.WarMachine.SituatedFixedExample
open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.CascadeBuild.FixedSupport
open DarkTower.AIF.PolicyPrecision SituatedFixedSlice SituatedFixedScores SituatedPlanSeparation
open scoped Classical
noncomputable section

theorem sizes : Fintype.card (Partial Unit Empty) = 12 ∧ Fintype.card (Option Verdict) = 4 := by decide

theorem normalizers :
    Z (lift (∅ : Finset Unit) {()}) 3 1 (by norm_num) (by norm_num) Unit Empty = 1536 ∧
    Z {()} 3 1 (by norm_num) (by norm_num) Unit Empty = 768 := by
  let F := Unit ⊕ Unit
  have fullS : (Finset.univ : Finset (Finset F)) =
      {∅, {.inl ()}, {.inr ()}, {.inl (), .inr ()}} := by decide
  have redS : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by decide
  have a : (∅ : Finset F) ∉ ({ {.inl ()}, {.inr ()}, {.inl (), .inr ()}} : Finset (Finset F)) := by decide
  have b : ({.inl ()} : Finset F) ∉ ({ {.inr ()}, {.inl (), .inr ()}} : Finset (Finset F)) := by decide
  have d : ({.inr ()} : Finset F) ≠ {.inl (), .inr ()} := by decide
  constructor <;> unfold Z <;> rw [Fintype.sum_prod_type, Fintype.sum_prod_type] <;>
    simp [planPreferenceWith, lift, Finset.sum_const, sizes.1, sizes.2, fullS, redS, Finset.sum_insert, a, b, d] <;>
    norm_num

def agrees (x : Plan Example.F Unit Empty Unit 2) (y : Plan Unit Unit Empty Unit 2)
    (o : ℕ → O) (β : PolicyTemperature) (p : P) (t : ℕ) (d : ℝ) :=
  x.freeEnergy (obs {()} ∘ o) p t = y.freeEnergy o p t ∧
  x.expectedFreeEnergy (obs {()} ∘ o) p t = y.expectedFreeEnergy o p t + ↑d ∧
  x.policyPosterior (obs {()} ∘ o) β t p = y.policyPosterior o β t p

def three (x : Plan Example.F Unit Empty Unit 2) (y : Plan Unit Unit Empty Unit 2)
    (o : ℕ → O) (β : PolicyTemperature) (p : P) :=
  agrees x y o β p 0 (2 * Real.log 2) ∧ agrees x y o β p 1 (Real.log 2) ∧ agrees x y o β p 2 0

theorem shifts (o : ℕ → O) (β : PolicyTemperature) (p : P) : three full trial o β p := by
  have h (t : ℕ) := onExample o β t p
  simp only [normalizers.1, normalizers.2, show (1536 : ℝ) / 768 = 2 by norm_num] at h
  exact ⟨by simpa [agrees] using h 0, by simpa [agrees] using h 1, by simpa [agrees] using h 2⟩

open SituatedFixedBuildHabit.Example (withLeft reducedHabit)

theorem ownShifts (o : ℕ → O) (β : PolicyTemperature) (p : P) :
    three (full.withHabit withLeft) (trial.withHabit reducedHabit) o β p := by
  rw [SituatedFixedBuildHabit.Example.equal, reducedHabit, Example.reduced]
  exact shifts o β p

open SituatedPlanChoice (G read)
open ExactBeliefTrajectory
def seen (_ : ℕ) := SituatedPlanChoice.obs initial.start initial.build.1

theorem pointScore (p : P) : trial.expectedFreeEnergy seen p 0 = G trial p := by
  obtain ⟨b, hb, h⟩ := belief p
  have eq : trial.beliefUnder seen p 0 = some b := by
    apply Option.map_injective belief_p_injective
    rw [Trial.beliefUnder, bayesUpdate_p, exactBeliefUpdate_def]
    rw [Option.map_some, funext h]
    simp only [exactUpdate, observationProbability, predictedState_noTransition, initialBeliefAsBelief,
      initial_mass, read, seen]
    rw [Finset.sum_eq_single initial]
    · simp only [if_true, mul_one, one_ne_zero, if_false, div_one, Option.some.injEq]
      funext s
      by_cases hs : s = initial <;> simp [hs]
    · intro s _ hs; simp [hs]
    · simp
  simp only [Trial.expectedFreeEnergy, G, Trial.gFrom, eq, hb]

theorem reducedValues :
    trial.expectedFreeEnergy seen π 0 = ↑(Real.log 768 + (Real.log 384 / 2 + Real.log 128 / 2)) ∧
    trial.expectedFreeEnergy seen ρ 0 = ↑(Real.log 768 + Real.log 768) := by
  have pos (n : ℕ) (z : O) : 0 < trial.gen.C.mass n z := by
    exact canonicalPlan_pos W n z
  have h := SituatedPlanPreferenceDecides.values trial.gen.C pos rfl rfl
  have total : Z W 3 1 (by norm_num) (by norm_num) Unit Empty = 768 := normalizers.2
  have lo (t : ℕ) (u : O) (e : u.1.1 = ∅) : trial.gen.C.mass t u = 1/768 := by
    change (canonicalPlan W).mass t u = _
    rw [show canonicalPlan (I := Unit) (J := Empty) W =
      normalizePlan (planPreferenceWith W 3 1 (by norm_num) (by norm_num)) from singletonPlan ()]
    change (if W ⊆ u.1.1 then (3:ℝ) else 1) / Z W 3 1 (by norm_num) (by norm_num) Unit Empty = _
    rw [e, total]
    norm_num [W]
  have hi : trial.gen.C.mass 2 SituatedPlanChoice.Z = 3/768 := by
    change (canonicalPlan W).mass 2 _ = _
    rw [show canonicalPlan (I := Unit) (J := Empty) W =
      normalizePlan (planPreferenceWith W 3 1 (by norm_num) (by norm_num)) from singletonPlan ()]
    change (if W ⊆ W then (3:ℝ) else 1) / Z W 3 1 (by norm_num) (by norm_num) Unit Empty = _
    rw [total, if_pos (show W ⊆ W from fun _ a => a)]
  dsimp only at h
  rw [lo 1 _ rfl, lo 2 SituatedPlanChoice.Y rfl, hi] at h
  rw [pointScore, pointScore]
  norm_num at h
  exact h

theorem fullValues :
    full.expectedFreeEnergy (obs {()} ∘ seen) π 0 =
      ↑(Real.log 768 + (Real.log 384 / 2 + Real.log 128 / 2) + 2 * Real.log 2) ∧
    full.expectedFreeEnergy (obs {()} ∘ seen) ρ 0 =
      ↑(Real.log 768 + Real.log 768 + 2 * Real.log 2) := by
  rw [(shifts seen ⟨1, one_pos⟩ π).1.2.1, (shifts seen ⟨1, one_pos⟩ ρ).1.2.1,
    reducedValues.1, reducedValues.2, EReal.coe_add, EReal.coe_add]
  exact ⟨rfl, rfl⟩

theorem order : trial.expectedFreeEnergy seen π 0 < trial.expectedFreeEnergy seen ρ 0 ∧
    full.expectedFreeEnergy (obs {()} ∘ seen) π 0 < full.expectedFreeEnergy (obs {()} ∘ seen) ρ 0 := by
  have h := SituatedPlanChoice.ranking
  rw [← pointScore, ← pointScore] at h
  simp only [reducedValues.1, reducedValues.2, fullValues.1, fullValues.2] at h ⊢
  norm_cast at h ⊢
  exact ⟨h, add_lt_add_left h _⟩

def freeSquare (_ : Unit) : DoubleSquare Example.F :=
  ⟨∅, ∅, ∅, {.inr ()}, ∅, 1, zero_le_one, le_rfl⟩
theorem freeReduced : reduce ∘ freeSquare = CertainSquare.sq := by
  funext i
  simp [freeSquare, reduce, CertainSquare.sq, Finset.ext_iff]

theorem missingWanted (s : Finset Example.F) (hs : Sum.inl () ∉ s) (u : Finset Unit)
    (f : Finset Example.F) (pos : 0 < cascadeStep freeSquare u s f) : Sum.inl () ∉ f :=
  fun hf => hs ((frozen _ ∅ (by simp [Fixed, freeSquare, DoubleSquare.needs]) u s f pos ()).mp hf)

open SituatedPlanChoice (flat)
def absentPref : Preference (SituatedOpenOutcome Example.F Unit Empty) :=
  canonicalPlan {.inl (), .inr ()}

theorem control (n : ℕ) (z : O) :
    let k := 1 / ∑ o, (PlanPreference (I := Unit) (J := Empty) ({.inl (), .inr ()} : Finset Example.F)).mass n o
    0 < k ∧ absentPref.mass n (obs ∅ z) = k * factWeight {()} z.1.1 ∧
    (G trial ρ - G trial π) = (G flat ρ - G flat π) + ↑(Real.log 3 / 2) := by
  refine ⟨div_pos one_pos (Finset.sum_pos' (fun _ _ => (weight_pos _ _).le)
    ⟨((∅, start), none, none), Finset.mem_univ _, weight_pos _ _⟩), ?_, ?_⟩
  · have eq : factWeight ({.inl (), .inr ()} : Finset Example.F) (lift ∅ z.1.1) = factWeight {()} z.1.1 := by
      by_cases h : () ∈ z.1.1
      · have e : z.1.1 = {()} := by ext x; cases x; simp [h]
        simp [e, factWeight, lift]
      · have e : z.1.1 = ∅ := by ext x; cases x; simp [h]
        simp [e, factWeight, lift]
    change factWeight _ (lift ∅ z.1.1) / _ = _
    rw [eq]
    ring
  · have h := SituatedPlanPreferenceDecides.difference flat.gen.C (fun _ _ => one_pos) rfl rfl
    change G flat ρ - G flat π = ↑(Real.log 2 + Real.log (1 / 1) / 2) at h
    rw [h, ← EReal.coe_add, ← pointScore, ← pointScore]
    rw [reducedValues.1, reducedValues.2, ← EReal.coe_sub]
    congr 1
    rw [show (768:ℝ) = 2 * 384 by norm_num, show (384:ℝ) = 3 * 128 by norm_num]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    norm_num
    ring

end
end DarkTower.WarMachine.SituatedFixedExample
