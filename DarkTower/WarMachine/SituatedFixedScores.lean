import DarkTower.WarMachine.SituatedFixedSlice
import DarkTower.AIF.EmbeddedPointEvidence
import DarkTower.AIF.EmbeddedPlanRisk
import DarkTower.AIF.ScaledLikelihood

/-!
# Scores on the fixed context slice

Paired plans have the same beliefs under the state embedding and the same F
on lifted evidence. With one positive preference ratio on the image, G shifts
by the remaining horizon times the negative log ratio, so the policy posterior
is unchanged at every common temperature. Unit 8 still owes the worked numbers,
cascade agreement under reduction and equality of independently built habits.
-/

namespace DarkTower.WarMachine.SituatedFixedScores
open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.CascadeBuild.FixedSupport
open DarkTower.AIF.PolicyPrecision SituatedFixedSlice EmbeddedPointEvidence
open scoped Classical
noncomputable section
variable {C V I J X : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] {T : ℕ}

def stateMap (c : Finset C) : SituatedBuildState V I J X ↪ SituatedBuildState (C ⊕ V) I J X :=
  ⟨state c, by
    intro a b eq
    simpa [state, SituatedBuildState.start, SituatedBuildState.finish, SituatedBuildState.build,
      Prod.ext_iff, (liftInjective c).eq_iff] using eq⟩
def obsMap (c : Finset C) : SituatedOpenOutcome V I J ↪ SituatedOpenOutcome (C ⊕ V) I J :=
  ⟨obs c, by
    intro a b eq
    simpa [obs, Prod.ext_iff, (liftInjective c).eq_iff] using eq⟩

variable {c : Finset C} {x : Plan (C ⊕ V) I J X T} {y : Plan V I J X T}
  (pair : Paired c x y) (o : ℕ → SituatedOpenOutcome V I J) (π : Policy (Move I J) T) (t : ℕ)
include pair
theorem embedded : Embedded (stateMap c) (obsMap c) y x := by
  obtain ⟨e, d, b, a, d0, b0, a0, _, _⟩ := pair
  exact ⟨e, ⟨d, fun s hs => by_contra fun hn => hs (d0 s hn)⟩,
    fun u s => ⟨b u s, fun r hr => by_contra fun hn => hr (b0 u s r hn)⟩,
    fun s => ⟨a s, fun z hz => by_contra fun hn => hz (a0 s z hn)⟩⟩

theorem evidence :
    Aligned (stateMap c) (y.beliefUnder o π t) (x.beliefUnder (obs c ∘ o) π t) ∧
    x.freeEnergy (obs c ∘ o) π t = y.freeEnergy o π t :=
  transport (embedded pair) o π t

variable (k : ℝ) (hk : 0 < k) (scale : ∀ n z, x.gen.C.mass n (obs c z) = k * y.gen.C.mass n z)
include hk scale
theorem score :
    x.expectedFreeEnergy (obs c ∘ o) π t =
      y.expectedFreeEnergy o π t + ↑((T - t : ℕ) * -Real.log k) := by
  have b := (evidence pair o π t).1
  unfold Trial.expectedFreeEnergy
  cases hy : y.beliefUnder o π t <;> cases hx : x.beliefUnder (obs c ∘ o) π t <;>
    simp only [hy, hx, Aligned] at b
  · exact (EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)).symm
  · rename_i s r
    split_ifs with ht
    · have h := embedded pair
      have rows : EmbeddedPlanRisk.Rows (stateMap c) (obsMap c)
          (planningModel y.gen.model s) (planningModel x.gen.model r) := ⟨b, h.step, h.read⟩
      obtain ⟨_, _, _, _, _, _, _, nx, ny⟩ := pair
      simp only [Trial.noveltyFrom, Trial.noveltyStep, nx, ny, mul_zero, Finset.sum_const_zero,
        EReal.coe_zero, sub_zero, expectedFreeEnergy_def]
      exact EmbeddedPlanRisk.horizon rows (Nat.sub_pos_of_lt ht) (restOfPolicy π t)
        _ _ k hk (fun n z => scale (t+n) z)
    · simp [Nat.sub_eq_zero_of_le (le_of_not_gt ht)]

theorem comparison (β : PolicyTemperature) :
    x.freeEnergy (obs c ∘ o) π t = y.freeEnergy o π t ∧
    x.expectedFreeEnergy (obs c ∘ o) π t =
      y.expectedFreeEnergy o π t + ↑((T - t : ℕ) * -Real.log k) ∧
    x.policyPosterior (obs c ∘ o) β t π = y.policyPosterior o β t π := by
  refine ⟨(evidence pair o π t).2, score pair o π t k hk scale, ?_⟩
  unfold Trial.policyPosterior
  rw [pair.1, funext fun p => (evidence pair o p t).2, funext fun p => score pair o p t k hk scale]
  simpa using extendedPolicyPosterior_shift β y.gen.E (fun p => y.freeEnergy o p t)
    (fun p => y.expectedFreeEnergy o p t) 0 ((T - t : ℕ) * -Real.log k) π

omit pair hk scale
def Z (w : Finset V) (hi lo : ℝ) (hl : 0 < lo) (hh : lo < hi) (I J : Type)
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] : ℝ :=
  ∑ z, (planPreferenceWith (I := I) (J := J) w hi lo hl hh).mass 0 z

theorem positiveZ (w : Finset V) (hi lo : ℝ) (hl : 0 < lo) (hh : lo < hi) :
    0 < Z w hi lo hl hh I J := by
  apply Finset.sum_pos'
    (fun z _ => (planPreferenceWith w hi lo hl hh).nonneg 0 z)
  refine ⟨((∅, start), none, none), Finset.mem_univ _, ?_⟩
  simp only [planPreferenceWith]
  split_ifs
  · exact hl.trans hh
  · exact hl

theorem normalized (c wc : Finset C) (hw : wc ⊆ c) (w : Finset V)
    (hi lo : ℝ) (hl : 0 < lo) (hh : lo < hi) (n : ℕ) (z : SituatedOpenOutcome V I J) :
    (normalizePlan (planPreferenceWith (lift wc w) hi lo hl hh)).mass n (obs c z) =
      (Z w hi lo hl hh I J / Z (lift wc w) hi lo hl hh I J) *
        (normalizePlan (planPreferenceWith w hi lo hl hh)).mass n z := by
  have sub : lift wc w ⊆ lift c z.1.1 ↔ w ⊆ z.1.1 := by
    constructor
    · intro h a ha
      simpa [lift] using h (show Sum.inr a ∈ lift wc w by simp [lift, ha])
    · rintro h (a|a) ha
      · simpa [lift] using hw (show a ∈ wc by simpa [lift] using ha)
      · simpa [lift] using h (show a ∈ w by simpa [lift] using ha)
  have pos := positiveZ (I := I) (J := J) w hi lo hl hh
  change (if lift wc w ⊆ lift c z.1.1 then hi else lo) / Z (lift wc w) hi lo hl hh I J =
    _ * ((if w ⊆ z.1.1 then hi else lo) / Z w hi lo hl hh I J)
  simp only [sub, div_mul_div_comm]
  rw [mul_comm (Z (lift wc w) hi lo hl hh I J), mul_div_mul_left _ _ pos.ne']

theorem normalizedComparison (pair : Paired c x y) (wc : Finset C) (hw : wc ⊆ c) (w : Finset V)
    (hi lo : ℝ) (hl : 0 < lo) (hh : lo < hi)
    (cx : x.gen.C = normalizePlan (planPreferenceWith (lift wc w) hi lo hl hh))
    (cy : y.gen.C = normalizePlan (planPreferenceWith w hi lo hl hh))
    (o : ℕ → SituatedOpenOutcome V I J) (β : PolicyTemperature) (t : ℕ) (π : Policy (Move I J) T) :
    let k := (T - t : ℕ) * Real.log (Z (lift wc w) hi lo hl hh I J / Z w hi lo hl hh I J)
    x.freeEnergy (obs c ∘ o) π t = y.freeEnergy o π t ∧
    x.expectedFreeEnergy (obs c ∘ o) π t = y.expectedFreeEnergy o π t + ↑k ∧
    x.policyPosterior (obs c ∘ o) β t π = y.policyPosterior o β t π := by
  have a := positiveZ (I := I) (J := J) w hi lo hl hh
  have b := positiveZ (I := I) (J := J) (lift wc w) hi lo hl hh
  have h := comparison pair o π t _ (div_pos a b) (by rw [cx, cy]; exact normalized c wc hw w hi lo hl hh) β
  rw [← Real.log_inv, inv_div] at h
  exact h

omit [DecidableEq I] [DecidableEq J] in
theorem singletonPlan (v : V) :
    canonicalPlan (I := I) (J := J) {v} =
      normalizePlan (planPreferenceWith {v} 3 1 (by norm_num) (by norm_num)) := by
  have eq : PlanPreference (I := I) (J := J) {v} =
      planPreferenceWith {v} 3 1 (by norm_num) (by norm_num) := by
    suffices h : (PlanPreference (I := I) (J := J) {v}).mass =
        (planPreferenceWith {v} 3 1 (by norm_num) (by norm_num) (I := I) (J := J)).mass by
      unfold PlanPreference planPreferenceWith at h ⊢
      congr
    funext t o
    by_cases h : v ∈ o.1.1 <;> simp [PlanPreference, planPreferenceWith, factWeight, factBase, h]
  rw [canonicalPlan, eq]

theorem onExample (o : ℕ → SituatedPlanSeparation.O) (β : PolicyTemperature) (t : ℕ)
    (π : SituatedPlanSeparation.P) :
    let d := (2 - t : ℕ) * Real.log (Z (lift (∅ : Finset Unit) {()}) 3 1 (by norm_num) (by norm_num) Unit Empty /
      Z {()} 3 1 (by norm_num) (by norm_num) Unit Empty)
    full.freeEnergy (obs {()} ∘ o) π t = SituatedPlanSeparation.trial.freeEnergy o π t ∧
    full.expectedFreeEnergy (obs {()} ∘ o) π t = SituatedPlanSeparation.trial.expectedFreeEnergy o π t + ↑d ∧
    full.policyPosterior (obs {()} ∘ o) β t π = SituatedPlanSeparation.trial.policyPosterior o β t π :=
  normalizedComparison instancePair ∅ (Finset.empty_subset _) {()} 3 1 (by norm_num) (by norm_num)
    (by rw [show lift (∅ : Finset Unit) {()} = {.inr ()} by simp [lift]]; exact singletonPlan _) (singletonPlan _) o β t π

open PolicyHorizon in
open EmbeddedPlanRisk.Example (point skew act noShift) in
theorem noCommonShift : ¬ ∃ d : ℝ, ∀ b, stepTerm (EmbeddedPlanRisk.Example.full b) act 0 (fun _ => skew) =
    stepTerm (point b) act 0 (fun _ => EmbeddedPlanRisk.Example.C) + ↑d := by
  rintro ⟨d, h⟩
  apply noShift
  refine ⟨d, fun b => ?_⟩
  simpa [stepTerm, stepAmbiguity, rowEntropy, point, EmbeddedPlanRisk.Example.full, EmbeddedPointEvidence.Example.toy,
    noTransition] using h b

end
end DarkTower.WarMachine.SituatedFixedScores
