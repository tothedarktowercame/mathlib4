import DarkTower.AIF.EmbeddedPointEvidence
import DarkTower.AIF.LevelRecordOfRun
import DarkTower.AIF.EmbeddedPlanRisk
import DarkTower.AIF.ScaledLikelihood

/-!
# Soft evidence on embedded trials

With positive reading kernels, corresponding beliefs stay aligned when the
likelihoods on the image differ by a positive factor independent of the state.
Each factor contributes its negative logarithm to the full F. A lifted message
has factor one. A single extra reading of weight w with constant leak l has
factor l ^ w. This file treats general trials, without the situated specialization.
-/

namespace DarkTower.AIF.EmbeddedSoftEvidence
open EmbeddedPointEvidence PolicyPrecision
open scoped Classical
noncomputable section

variable {S R O P U Ω Λ : Type*} [Fintype Ω] [Fintype Λ] {T : ℕ}
section
variable [DecidableEq Λ]

theorem factor (e : Ω ↪ Λ) (K : S → Ω → ℝ) (L : R → Λ → ℝ) (i : S ↪ R)
    (ξ : Ω → ℝ) (η : Λ → ℝ) (s : S) (hK : ∀ w, L (i s) (e w) = K s w)
    (hξ : ∀ w, η (e w) = ξ w) :
    softLikelihood L η (i s) =
      (∏ z ∈ Finset.univ \ Finset.univ.image e, L (i s) z ^ η z) * softLikelihood K ξ s := by
  unfold softLikelihood
  rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image e)), Finset.prod_image e.injective.injOn]
  simp only [hK, hξ]

theorem lifted (e : Ω ↪ Λ) (K : S → Ω → ℝ) (L : R → Λ → ℝ) (i : S ↪ R)
    (ξ : Ω → ℝ) (η : Λ → ℝ) (s : S) (hK : ∀ w, L (i s) (e w) = K s w)
    (hξ : Copies e ξ η) : softLikelihood L η (i s) = softLikelihood K ξ s := by
  rw [factor e K L i ξ η s hK hξ.1, Finset.prod_eq_one, one_mul]
  intro z hz
  have off : z ∉ Set.range e := by simpa [Set.mem_range] using (Finset.mem_sdiff.mp hz).2
  rw [hξ.2 z off, Real.rpow_zero]

theorem extra (e : Ω ↪ Λ) (K : S → Ω → ℝ) (L : R → Λ → ℝ) (i : S ↪ R)
    (ξ : Ω → ℝ) (η : Λ → ℝ) (s : S) (hK : ∀ w, L (i s) (e w) = K s w)
    (hξ : ∀ w, η (e w) = ξ w) (z : Λ) (hz : z ∉ Set.range e)
    (off : ∀ v, v ∉ Set.range e → v ≠ z → η v = 0) :
    softLikelihood L η (i s) = L (i s) z ^ η z * softLikelihood K ξ s := by
  rw [factor e K L i ξ η s hK hξ, Finset.prod_eq_single z]
  · intro v hv ne
    rw [off v (by simpa [Set.mem_range] using (Finset.mem_sdiff.mp hv).2) ne, Real.rpow_zero]
  · intro hn; exact (hn (by simpa [Set.mem_range] using hz)).elim

end
variable [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Fintype O] [DecidableEq O] [Fintype P] [DecidableEq P]
variable {i : S ↪ R} {j : O ↪ P} {x : Trial S O U T} {y : Trial R P U T}
  (h : Embedded i j x y) (K : S → Ω → ℝ) (L : R → Λ → ℝ)
  (hk : ∀ s w, 0 < K s w) (hl : ∀ r z, 0 < L r z)
  (ξ : ℕ → Ω → ℝ) (η : ℕ → Λ → ℝ) (d : ℕ → ℝ)
  (hd : ∀ n s, softLikelihood L (η n) (i s) = d n * softLikelihood K (ξ n) s)
  (hp : ∀ n, 0 < d n) (p : Policy U T) (t : ℕ)

include h hd hp
theorem transportSoft :
    Aligned i (x.softBeliefUnder K (fun s z => (hk s z).le) ξ p t)
      (y.softBeliefUnder L (fun s z => (hl s z).le) η p t) ∧
    y.softFreeEnergy L (fun s z => (hl s z).le) η p t =
      x.softFreeEnergy K (fun s z => (hk s z).le) ξ p t + ↑(∑ n ∈ Finset.range (t+1), -Real.log (d n)) := by
  have step (n : ℕ) {a b} (r : Copies i a b) :
      softEvidence L (η n) b = d n * softEvidence K (ξ n) a := by
    unfold softEvidence
    rw [sumImage i _ (fun z hz => by rw [r.2 z hz, mul_zero]), Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [r.1, ← mul_assoc]; exact congrArg (· * a s) (hd n s)
  have update (n : ℕ) {a b} (r : Copies i a b) {s u}
      (hs : softUpdate K (ξ n) a = some s)
      (hu : softUpdate L (η n) b = some u) : Copies i s u ∧
      -Real.log (softEvidence L (η n) b) = -Real.log (softEvidence K (ξ n) a) + -Real.log (d n) := by
    have ne : softEvidence K (ξ n) a ≠ 0 := by intro h; simp [softUpdate, h] at hs
    rw [step n r, Real.log_mul (hp n).ne' ne]
    refine ⟨?_, by ring⟩
    unfold softUpdate at hs hu
    rw [step n r, if_neg (mul_ne_zero (hp n).ne' ne)] at hu
    simp only [ne, if_false, Option.some.injEq] at hs hu
    rw [← hs, ← hu]
    refine ⟨fun z => ?_, fun z hz => by simp [r.2 z hz]⟩
    dsimp only
    rw [r.1, show softLikelihood L (η n) (i z) = _ from hd n z,
      mul_assoc, mul_div_mul_left _ _ (hp n).ne']
  have left (n : ℕ) := Option.isSome_iff_exists.mp (x.softBeliefUnder_isSome_of_pos K (fun s z => (hk s z).le) ξ hk p n)
  have right (n : ℕ) := Option.isSome_iff_exists.mp (y.softBeliefUnder_isSome_of_pos L (fun s z => (hl s z).le) η hl p n)
  induction t with
  | zero =>
    obtain ⟨s, hs⟩ := left 0
    obtain ⟨u, hu⟩ := right 0
    have a := softBayes_eq_some _ _ _ _ _ _ _ hs
    have b := softBayes_eq_some _ _ _ _ _ _ _ hu
    rw [predictedState_noTransition] at a b
    have w := update 0 h.initial a b
    refine ⟨by rw [hs, hu]; exact w.1, ?_⟩
    rw [Trial.softFreeEnergy, Trial.softFreeEnergy, y.softStepFreeEnergy_zero _ _ _ _ hu,
      x.softStepFreeEnergy_zero _ _ _ _ hs, predictedState_noTransition, predictedState_noTransition]
    rw [Finset.sum_range_one, ← EReal.coe_add]
    exact congrArg (fun z : ℝ => (z : EReal)) w.2
  | succ n ih =>
    obtain ⟨s, hs⟩ := left n
    obtain ⟨u, hu⟩ := right n
    obtain ⟨a, ha⟩ := left (n+1)
    obtain ⟨b, hb⟩ := right (n+1)
    rw [hs, hu] at ih
    have r := predicted (h.step (x.actionAt p n)) (show Copies i s.p u.p from ih.1)
    have w := update (n+1) r (softBayes_eq_some _ _ _ _ _ _ _
      ((x.softBeliefUnder_succ _ _ _ _ _ hs).symm.trans ha)) (softBayes_eq_some _ _ _ _ _ _ _
      ((y.softBeliefUnder_succ _ _ _ _ _ hu).symm.trans hb))
    refine ⟨by rw [ha, hb]; exact w.1, ?_⟩
    rw [Trial.softFreeEnergy, Trial.softFreeEnergy, y.softStepFreeEnergy_succ _ _ _ _ _ hu hb,
      x.softStepFreeEnergy_succ _ _ _ _ _ hs ha, Finset.sum_range_succ, EReal.coe_add]
    rw [ih.2, show y.actionAt p n = x.actionAt p n from rfl, w.2, EReal.coe_add]
    ac_rfl

variable (k : ℝ) (hk' : 0 < k) (scale : ∀ n z, y.gen.C.mass n (j z) = k * x.gen.C.mass n z)
  (nx : ∀ o s, x.novelty o s = 0) (ny : ∀ o s, y.novelty o s = 0)
include hk' scale nx ny
theorem score :
    y.gFrom (y.softBeliefUnder L (fun s z => (hl s z).le) η) p t =
      x.gFrom (x.softBeliefUnder K (fun s z => (hk s z).le) ξ) p t + ↑((T - t : ℕ) * -Real.log k) := by
  have b := (transportSoft h K L hk hl ξ η d hd hp p t).1
  unfold Trial.gFrom
  cases a : x.softBeliefUnder K _ ξ p t <;> cases r : y.softBeliefUnder L _ η p t <;>
    simp only [a, r, Aligned] at b
  · exact (EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)).symm
  · rename_i s u
    split_ifs with ht
    · have rows : EmbeddedPlanRisk.Rows i j (planningModel x.gen.model s) (planningModel y.gen.model u) :=
        ⟨b, h.step, h.read⟩
      simp only [Trial.noveltyFrom, Trial.noveltyStep, nx, ny, mul_zero, Finset.sum_const_zero,
        EReal.coe_zero, sub_zero, expectedFreeEnergy_def]
      exact EmbeddedPlanRisk.horizon rows (Nat.sub_pos_of_lt ht) (restOfPolicy p t) _ _ k hk' (fun n z => scale (t+n) z)
    · simp [Nat.sub_eq_zero_of_le (le_of_not_gt ht)]

theorem posterior [Fintype U] (β : PolicyTemperature) :
    y.posteriorFrom (y.softBeliefUnder L (fun s z => (hl s z).le) η)
      (y.softFreeEnergy L (fun s z => (hl s z).le) η) β t p =
    x.posteriorFrom (x.softBeliefUnder K (fun s z => (hk s z).le) ξ)
      (x.softFreeEnergy K (fun s z => (hk s z).le) ξ) β t p := by
  unfold Trial.posteriorFrom
  rw [h.habit, funext fun u => (transportSoft h K L hk hl ξ η d hd hp u t).2,
    funext fun u => score h K L hk hl ξ η d hd hp u t k hk' scale nx ny]
  exact extendedPolicyPosterior_shift β _ _ _ _ _ p

end
end DarkTower.AIF.EmbeddedSoftEvidence
