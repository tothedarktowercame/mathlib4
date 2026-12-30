import DarkTower.AIF.ClosedTrial
import DarkTower.AIF.EmbeddedSoftEvidence

/-!
For closed states, unchanged outcomes and preferences, and zero novelty,
soft readings through the same positive kernel preserve beliefs on the
image, accumulated F, G and the policy posterior at common temperature.
Hard readings on the image allow a constant preference ratio, shifting G
only. We give one renormalised outcome cut. Situated closure, general
renormalisation, hard readings outside the image, stopping and learning
are outside this result.
-/
namespace DarkTower.AIF.ClosedTrialScores
open ClosedTrial EmbeddedPointEvidence PolicyPrecision
noncomputable section
variable {S R O P U Ω : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  [Fintype O] [DecidableEq O] [Fintype P] [DecidableEq P] {T : ℕ}

theorem same [Fintype Ω] [Fintype U] (i : S ↪ R) (y : Trial R P U T)
    (hc : Closed i (Function.Embedding.refl P) y)
    (L : R → Ω → ℝ) (hl : ∀ r z, 0 < L r z) (ny : ∀ o s, y.novelty o s = 0)
    (ξ : ℕ → Ω → ℝ) (p : Policy U T) (t : ℕ) (β : PolicyTemperature) :
    let x := restrict i (Function.Embedding.refl P) y hc y.gen.C
    let K := fun s z => L (i s) z
    let hk := fun s z => (hl (i s) z).le
    let hn := fun r z => (hl r z).le
    Aligned i (x.softBeliefUnder K hk ξ p t) (y.softBeliefUnder L hn ξ p t) ∧
    y.softFreeEnergy L hn ξ p t = x.softFreeEnergy K hk ξ p t ∧
    y.gFrom (y.softBeliefUnder L hn ξ) p t = x.gFrom (x.softBeliefUnder K hk ξ) p t ∧
    y.posteriorFrom (y.softBeliefUnder L hn ξ) (y.softFreeEnergy L hn ξ) β t p =
      x.posteriorFrom (x.softBeliefUnder K hk ξ) (x.softFreeEnergy K hk ξ) β t p := by
  let e := embedded i _ y hc y.gen.C
  have a := EmbeddedSoftEvidence.transportSoft e _ L (fun s z => hl (i s) z) hl ξ ξ
    (fun _ => 1) (fun n s => (one_mul _).symm) (fun _ => one_pos) p t
  have g := EmbeddedSoftEvidence.score e _ L (fun s z => hl (i s) z) hl ξ ξ
    (fun _ => 1) (fun n s => (one_mul _).symm) (fun _ => one_pos) p t 1 one_pos
    (fun _ _ => (one_mul _).symm) (fun o s => ny o (i s)) ny
  have b := EmbeddedSoftEvidence.posterior e _ L (fun s z => hl (i s) z) hl ξ ξ
    (fun _ => 1) (fun n s => (one_mul _).symm) (fun _ => one_pos) p t 1 one_pos
    (fun _ _ => (one_mul _).symm) (fun o s => ny o (i s)) ny β
  simpa using And.intro a.1 (And.intro a.2 (And.intro g b))

section Hard
variable {i : S ↪ R} {j : O ↪ P} {x : Trial S O U T} {y : Trial R P U T}
  (e : Embedded i j x y) (nx : ∀ o s, x.novelty o s = 0) (ny : ∀ o s, y.novelty o s = 0)
  (k : ℝ) (hk : 0 < k) (scale : ∀ n z, y.gen.C.mass n (j z) = k * x.gen.C.mass n z)
  (o : ℕ → O) (π : Policy U T) (t : ℕ)
include e nx ny hk scale
theorem hardScore :
    y.expectedFreeEnergy (j ∘ o) π t =
      x.expectedFreeEnergy o π t + ↑((T - t : ℕ) * -Real.log k) := by
  have b := (transport e o π t).1
  unfold Trial.expectedFreeEnergy
  cases hx : x.beliefUnder o π t <;> cases hy : y.beliefUnder (j ∘ o) π t <;>
    simp only [hx, hy, Aligned] at b
  · exact (EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)).symm
  · rename_i s r
    split_ifs with ht
    · have rows : EmbeddedPlanRisk.Rows i j
          (planningModel x.gen.model s) (planningModel y.gen.model r) := ⟨b, e.step, e.read⟩
      simp only [Trial.noveltyFrom, Trial.noveltyStep, nx, ny, mul_zero, Finset.sum_const_zero,
        EReal.coe_zero, sub_zero, expectedFreeEnergy_def]
      exact EmbeddedPlanRisk.horizon rows (Nat.sub_pos_of_lt ht) (restOfPolicy π t)
        _ _ k hk (fun n z => scale (t+n) z)
    · simp [Nat.sub_eq_zero_of_le (le_of_not_gt ht)]

theorem hard [Fintype U] (β : PolicyTemperature) :
    y.freeEnergy (j ∘ o) π t = x.freeEnergy o π t ∧
    y.expectedFreeEnergy (j ∘ o) π t = x.expectedFreeEnergy o π t + ↑((T - t : ℕ) * -Real.log k) ∧
    y.policyPosterior (j ∘ o) β t π = x.policyPosterior o β t π := by
  refine ⟨(transport e o π t).2, hardScore e nx ny k hk scale o π t, ?_⟩
  unfold Trial.policyPosterior
  rw [e.habit, funext fun p => (transport e o p t).2, funext fun p => hardScore e nx ny k hk scale o p t]
  simpa using extendedPolicyPosterior_shift β x.gen.E (fun p => x.freeEnergy o p t)
    (fun p => x.expectedFreeEnergy o p t) 0 ((T - t : ℕ) * -Real.log k) π
end Hard

theorem sameHard [Fintype U] (i : S ↪ R) (y : Trial R P U T)
    (hc : Closed i (Function.Embedding.refl P) y) (ny : ∀ o s, y.novelty o s = 0)
    (o : ℕ → P) (π : Policy U T) (t : ℕ) (β : PolicyTemperature) :
    let x := restrict i (Function.Embedding.refl P) y hc y.gen.C
    y.freeEnergy o π t = x.freeEnergy o π t ∧
    y.expectedFreeEnergy o π t = x.expectedFreeEnergy o π t ∧
    y.policyPosterior o β t π = x.policyPosterior o β t π := by
  have eq : (Function.Embedding.refl P) ∘ o = o := rfl
  simpa [eq] using hard (embedded i _ y hc y.gen.C) (fun z s => ny z (i s)) ny 1 one_pos
    (fun _ _ => (one_mul _).symm) o π t β

namespace Fixture
open ClosedTrial.Example PolicyRollout PolicyHorizon ExactBeliefTrajectory

def seen (_ : ℕ) := some false
def policy : Policy Unit 1 := fun _ => ()
theorem fullG (π : Policy Unit 1) : full.expectedFreeEnergy seen π 0 = 0 := by
  cases hb : full.beliefUnder seen π 0 with
  | none =>
    rw [Trial.beliefUnder, bayesUpdate_eq_none_iff] at hb
    norm_num [observationProbability, predictedState_noTransition, full, EmbeddedPointEvidence.Example.toy,
      noTransition, initialBeliefAsBelief, seen] at hb
  | some b =>
    simp only [Trial.expectedFreeEnergy, hb, dif_pos Nat.one_pos, Nat.sub_zero, expectedFreeEnergy_def,
      horizonEFE, Fin.sum_univ_one, stepTerm, stepAmbiguity, rowEntropy, Trial.noveltyFrom, Trial.noveltyStep]
    simp [stepRisk, planningModel, full, EmbeddedPointEvidence.Example.toy, noTransition,
      Preference.shift, predictedOutcome, rolloutState_succ, rolloutState_zero, b.sum_one]

theorem values (β : PolicyTemperature) :
    full.expectedFreeEnergy seen policy 0 = small.expectedFreeEnergy seen policy 0 ∧
    small.expectedFreeEnergy seen policy 0 = 0 ∧
    full.policyPosterior seen β 0 policy = small.policyPosterior seen β 0 policy ∧
    small.policyPosterior seen β 0 policy = 1 := by
  have eq := sameHard keep full closed (fun _ _ => rfl) seen policy 0 β
  refine ⟨eq.2.1, eq.2.1.symm.trans (fullG _), eq.2.2, eq.2.2.symm.trans ?_⟩
  simp only [Trial.policyPosterior, extendedPolicyPosterior, extendedPolicyWeight, fullG,
    show ∀ π, full.freeEnergy seen π 0 = 0 from fun π => (firstEvidence π).2,
    mul_zero, neg_zero, sub_zero, EReal.exp_zero, mul_one]
  simp [full, EmbeddedPointEvidence.Example.toy, Habit.uniform]
theorem softG (β : PolicyTemperature) (ξ : ℕ → Unit → ℝ) :
    full.gFrom (full.softBeliefUnder (fun _ _ => 1) (fun _ _ => zero_le_one) ξ) policy 0 =
    small.gFrom (small.softBeliefUnder (fun _ _ => 1) (fun _ _ => zero_le_one) ξ) policy 0 :=
  (same keep full closed _ (fun _ _ => one_pos) (fun _ _ => rfl) ξ policy 0 β).2.2.1
def halves : Preference Bool := Preference.constant (fun _ => 1/2) (fun _ => by norm_num)
theorem canonical : halves.IsCanonical := by intro n; norm_num [halves]
theorem cutClosed : Closed keep keep full :=
  ⟨closed.initial, closed.step, fun s _ ho => if_neg (fun eq => ho ⟨s, eq⟩)⟩
def cut := restrict keep keep full cutClosed halves

theorem control (β : PolicyTemperature) :
    let obs := fun _ : ℕ => false
    full.expectedFreeEnergy seen policy 0 = cut.expectedFreeEnergy obs policy 0 + ↑(-Real.log 2) ∧
    cut.expectedFreeEnergy obs policy 0 = ↑(Real.log 2) ∧
    full.expectedFreeEnergy seen policy 0 ≠ cut.expectedFreeEnergy obs policy 0 ∧
    full.policyPosterior seen β 0 policy = cut.policyPosterior obs β 0 policy := by
  have cmp := hard (embedded keep keep full cutClosed halves) (fun _ _ => rfl) (fun _ _ => rfl)
    2 (by norm_num) (fun n z => by norm_num [restrict, full, EmbeddedPointEvidence.Example.toy, halves])
    (fun _ => false) policy 0 β
  have g : full.expectedFreeEnergy seen policy 0 =
      cut.expectedFreeEnergy (fun _ => false) policy 0 + ↑(-Real.log 2) := by
    have eq : keep ∘ (fun _ : ℕ => false) = seen := rfl
    simpa [eq, cut] using cmp.2.1
  have value : cut.expectedFreeEnergy (fun _ => false) policy 0 = ↑(Real.log 2) := by
    rw [fullG] at g
    simpa only [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero, zero_add]
      using congrArg (· + (Real.log 2 : EReal)) g.symm
  refine ⟨g, value, ?_, cmp.2.2⟩
  rw [fullG, value]
  exact (EReal.coe_pos.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2))).ne

end Fixture
end
end DarkTower.AIF.ClosedTrialScores
