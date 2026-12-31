import DarkTower.WarMachine.SituatedFixedScores
import DarkTower.WarMachine.SituatedFixedExample
import DarkTower.AIF.EmbeddedSoftEvidence
import DarkTower.AIF.SituatedBuildJoin

/-!
For paired plans with positive leak, lifting a soft finish message preserves
beliefs on the slice and F. A common positive preference ratio shifts G by
the remaining horizon times its negative log and preserves the posterior at
a common temperature. One extra reading at turn zero adds a common surprise.
This does not treat arbitrary changes to the on-slice weights or zero leak.
-/
namespace DarkTower.WarMachine.SituatedFixedSoftScores
open DarkTower.AIF DarkTower.AIF.CascadeBuild DarkTower.AIF.CascadeBuild.FixedSupport
open PolicyPrecision SituatedFixedSlice SituatedFixedScores EmbeddedPointEvidence
open scoped Classical
noncomputable section

variable {C V I J X : Type} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] {T : ℕ}

def finishMap (c : Finset C) : Finset V ↪ Finset (C ⊕ V) := ⟨lift c, liftInjective c⟩
def liftMsg (c : Finset C) (ξ : ℕ → Finset V → ℝ) (n : ℕ) :=
  Function.extend (finishMap c) (ξ n) (fun _ => 0)

omit [Fintype C] [Fintype V] in
theorem copies (c : Finset C) (ξ : ℕ → Finset V → ℝ) (n : ℕ) :
    Copies (finishMap c) (ξ n) (liftMsg c ξ n) := by
  refine ⟨fun z => (liftInjective c).extend_apply _ _ _, fun z hz => ?_⟩
  exact Function.extend_apply' _ _ _ hz

omit [Fintype C] [Fintype V] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X] in
theorem kernel (c : Finset C) (l : ℝ) (s : SituatedBuildState V I J X) (ω : Finset V) :
    softEndKernel l (state c s) (lift c ω) = softEndKernel l s ω := by
  simp [softEndKernel, state, SituatedBuildState.finish, (liftInjective c).eq_iff]
variable {c : Finset C} {x : Plan (C ⊕ V) I J X T} {y : Plan V I J X T}
  {l : ℝ} (hl : 0 < l) (ξ : ℕ → Finset V → ℝ) (η : ℕ → Finset (C ⊕ V) → ℝ)
  (π : Policy (Move I J) T) (t : ℕ) (β : PolicyTemperature)

def beliefs (a : Plan V I J X T) := a.softBeliefUnder (softEndKernel l)
  (fun s z => (softEndKernel_pos hl s z).le) ξ
def free (a : Plan V I J X T) := a.softFreeEnergy (softEndKernel l)
  (fun s z => (softEndKernel_pos hl s z).le) ξ

def Results (x : Plan (C ⊕ V) I J X T) (y : Plan V I J X T) (c : Finset C)
    (df dg : ℝ) : Prop :=
  Aligned (stateMap c) (beliefs hl ξ y π t) (beliefs hl η x π t) ∧
  free hl η x π t = free hl ξ y π t + ↑df ∧
  x.gFrom (beliefs hl η x) π t = y.gFrom (beliefs hl ξ y) π t + ↑dg ∧
  x.posteriorFrom (beliefs hl η x) (free hl η x) β t π =
    y.posteriorFrom (beliefs hl ξ y) (free hl ξ y) β t π

theorem compare (pair : Paired c x y) (k : ℝ) (hk : 0 < k)
    (scale : ∀ n z, x.gen.C.mass n (obs c z) = k * y.gen.C.mass n z)
    (d : ℕ → ℝ) (hp : ∀ n, 0 < d n)
    (hd : ∀ n (s : SituatedBuildState V I J X), softLikelihood (softEndKernel l) (η n) (state c s) =
      d n * softLikelihood (softEndKernel l) (ξ n) s) :
    Results hl ξ η π t β x y c (∑ n ∈ Finset.range (t+1), -Real.log (d n))
      ((T - t : ℕ) * -Real.log k) := by
  have h := embedded pair
  have a := EmbeddedSoftEvidence.transportSoft h _ _ (softEndKernel_pos hl) (softEndKernel_pos hl)
    ξ η d hd hp π t
  obtain ⟨_, _, _, _, _, _, _, nx, ny⟩ := pair
  exact ⟨a.1, a.2, EmbeddedSoftEvidence.score h _ _ (softEndKernel_pos hl) (softEndKernel_pos hl)
    ξ η d hd hp π t k hk scale ny nx, EmbeddedSoftEvidence.posterior h _ _ (softEndKernel_pos hl)
    (softEndKernel_pos hl) ξ η d hd hp π t k hk scale ny nx β⟩

theorem comparison (pair : Paired c x y) (k : ℝ) (hk : 0 < k)
    (scale : ∀ n z, x.gen.C.mass n (obs c z) = k * y.gen.C.mass n z) :
    Results hl ξ (liftMsg c ξ) π t β x y c 0 ((T - t : ℕ) * -Real.log k) := by
  have h := compare hl ξ (liftMsg c ξ) π t β pair k hk scale (fun _ => 1) (fun _ => one_pos)
    (fun n s => by
      rw [one_mul]
      exact EmbeddedSoftEvidence.lifted (finishMap c) _ _ (stateMap c) _ _ s
        (kernel c l s) (copies c ξ n))
  simpa using h

theorem freeEq {g : ℝ} (h : Results hl ξ η π t β x y c 0 g) :
    free hl η x π t = free hl ξ y π t := by simpa using h.2.1

theorem normalizedComparison (pair : Paired c x y) (wc : Finset C) (hw : wc ⊆ c) (w : Finset V)
    (hi lo : ℝ) (hlo : 0 < lo) (hhi : lo < hi)
    (cx : x.gen.C = normalizePlan (planPreferenceWith (lift wc w) hi lo hlo hhi))
    (cy : y.gen.C = normalizePlan (planPreferenceWith w hi lo hlo hhi)) :
    Results hl ξ (liftMsg c ξ) π t β x y c 0
      ((T - t : ℕ) * Real.log (Z (lift wc w) hi lo hlo hhi I J / Z w hi lo hlo hhi I J)) := by
  have a := positiveZ (I := I) (J := J) w hi lo hlo hhi
  have b := positiveZ (I := I) (J := J) (lift wc w) hi lo hlo hhi
  have h := comparison hl ξ π t β pair _ (div_pos a b)
    (by rw [cx, cy]; exact normalized c wc hw w hi lo hlo hhi)
  rw [← Real.log_inv, inv_div] at h
  exact h

open SituatedPlanSeparation (trial P initial initial_mass)

def message (_ : ℕ) (u : Finset Unit) : ℝ := if u = ∅ then 1 else 1/2
def extraMsg (w : ℝ) (n : ℕ) (v : Finset (Unit ⊕ Unit)) :=
  if v = ∅ ∧ n = 0 then w else liftMsg {()} message n v

theorem onExample (p : P) (t : ℕ) (β : PolicyTemperature) :
    Results hl message (liftMsg {()} message) p t β full trial {()} 0
      ((2 - t : ℕ) * Real.log 2) := by
  have h := normalizedComparison hl message p t β instancePair ∅ (Finset.empty_subset _) {()}
    3 1 (by norm_num) (by norm_num)
    (by rw [show lift (∅ : Finset Unit) {()} = {.inr ()} by simp [lift]]; exact singletonPlan _) (singletonPlan _)
  rw [SituatedFixedExample.normalizers.1, SituatedFixedExample.normalizers.2,
    show (1536 : ℝ) / 768 = 2 by norm_num] at h
  exact h

theorem control (w : ℝ) (_hw : 0 < w) (p : P) (t : ℕ) (β : PolicyTemperature) :
    Results hl message (extraMsg w) p t β full trial {()} (-w * Real.log l)
      ((2 - t : ℕ) * Real.log 2) := by
  let e := finishMap (V := Unit) {()}
  have ne (u) : e u ≠ ∅ := by simp [e, finishMap, lift]
  have off : ∅ ∉ Set.range e := fun ⟨u, hu⟩ => ne u hu
  let d := fun n => if n = 0 then l ^ w else 1
  have hp (n) : 0 < d n := by unfold d; split_ifs <;> positivity
  have h := compare hl message (extraMsg w) p t β instancePair (1/2) (by norm_num)
    (by
      have r := normalized (I := Unit) (J := Empty) {()} ∅ (Finset.empty_subset _) {()}
        3 1 (by norm_num) (by norm_num)
      rw [SituatedFixedExample.normalizers.1, SituatedFixedExample.normalizers.2,
        show (768 : ℝ) / 1536 = 1/2 by norm_num, show lift (∅ : Finset Unit) {()} = {.inr ()} by simp [lift]] at r
      rw [← singletonPlan (I := Unit) (J := Empty) (Sum.inr ()),
        ← singletonPlan (I := Unit) (J := Empty) ()] at r
      exact r) d hp (fun n s => by
        rw [← show stateMap {()} s = state {()} s from rfl]
        rw [EmbeddedSoftEvidence.extra e _ _ _ (message n) _ s (kernel _ _ s)
          (fun u => by rw [extraMsg, if_neg (fun h => ne u h.1)]; exact (copies {()} message n).1 u)
          ∅ off (fun v hv hn => by simp [extraMsg, hn, (copies {()} message n).2 v hv])]
        have hn : ∅ ≠ (stateMap {()} s).finish := (ne s.finish).symm
        simp [softEndKernel, hn, d, extraMsg, (copies {()} message n).2 _ off])
  rw [Finset.sum_eq_single_of_mem 0 (by simp) (fun n _ hn => by simp [d, hn])] at h
  simpa [d, Real.log_rpow hl, show (1 : ℝ) / 2 = 2⁻¹ by norm_num] using h

theorem initialF (p : P) : free hl message trial p 0 = ↑(-(1/2 : ℝ) * Real.log l) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    (trial.softBeliefUnder_isSome_of_pos _ _ message (softEndKernel_pos hl) p 0)
  rw [free, Trial.softFreeEnergy, trial.softStepFreeEnergy_zero _ _ _ _ hb, predictedState_noTransition]
  have all : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by decide
  unfold softEvidence
  rw [Finset.sum_eq_single_of_mem initial (Finset.mem_univ _)
    (fun s _ hs => by simp [initialBeliefAsBelief, initial_mass, hs])]
  simp [initialBeliefAsBelief, initial_mass, softLikelihood, all, message, softEndKernel,
    initial, SituatedBuildState.finish, Real.log_rpow hl]

include hl in
theorem positiveShift {w : ℝ} (hw : 0 < w) (h : l < 1) : 0 < -w * Real.log l :=
  mul_pos_of_neg_of_neg (neg_neg_of_pos hw) (Real.log_neg hl h)

end
end DarkTower.WarMachine.SituatedFixedSoftScores
