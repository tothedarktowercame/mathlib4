import DarkTower.WarMachine.SituatedReturnDominance

/-!
# Selection under equal finite scores

At horizon one, if all policies have the same finite step-zero `F` and `G`,
strict habit dominance determines the selected action.  The same hypotheses
also supply a settled soft turn.
-/

namespace DarkTower.WarMachine.SelectsOfEqualScores

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision

variable {S O U Ω : Type*} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype U] [DecidableEq U]
  [Nonempty U] [Nontrivial U] [Fintype Ω]

private theorem eReal_exists_coe {a : EReal} (ht : a ≠ ⊤) (hb : a ≠ ⊥) :
    ∃ r : ℝ, a = (r : EReal) := by
  induction a using EReal.rec <;> simp_all

omit [Nonempty U] [Nontrivial U] in
theorem softYields_action_eq
    (x : Trial S O U 1) (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
    (ξ : ℕ → Ω → ℝ) (uR : U)
    (hF : ∀ π π', x.softFreeEnergy K hK ξ π 0 =
      x.softFreeEnergy K hK ξ π' 0)
    (hFtop : x.softFreeEnergy K hK ξ (fun _ => uR) 0 ≠ ⊤)
    (hFbot : x.softFreeEnergy K hK ξ (fun _ => uR) 0 ≠ ⊥)
    (hG : ∀ π π', x.gFrom (x.softBeliefUnder K hK ξ) π 0 =
      x.gFrom (x.softBeliefUnder K hK ξ) π' 0)
    (hGtop : x.gFrom (x.softBeliefUnder K hK ξ) (fun _ => uR) 0 ≠ ⊤)
    (hGbot : x.gFrom (x.softBeliefUnder K hK ξ) (fun _ => uR) 0 ≠ ⊥)
    (hw : ∀ π, π ≠ (fun _ : Fin 1 => uR) →
      x.gen.E.weight π < x.gen.E.weight (fun _ => uR))
    (r : TurnOutput U) (hr : x.SoftYields K hK ξ 0 (by norm_num) r) :
    r.action = uR := by
  obtain ⟨f, hf⟩ := eReal_exists_coe hFtop hFbot
  obtain ⟨g, hg⟩ := eReal_exists_coe hGtop hGbot
  refine SituatedReturnDominance.selectsFrom_eq_return_of_weight_dominates
    x (x.softBeliefUnder K hK ξ) (x.softFreeEnergy K hK ξ)
    r.temperature f g ?_ ?_ uR hw hr.2
  · intro π
    rw [hF π (fun _ => uR), hf]
  · intro π
    rw [hG π (fun _ => uR), hg]

theorem softYields_exists
    (x : Trial S O U 1) (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)
    (ξ : ℕ → Ω → ℝ) (uR : U)
    (_hF : ∀ π π', x.softFreeEnergy K hK ξ π 0 =
      x.softFreeEnergy K hK ξ π' 0)
    (hFtop : x.softFreeEnergy K hK ξ (fun _ => uR) 0 ≠ ⊤)
    (_hFbot : x.softFreeEnergy K hK ξ (fun _ => uR) 0 ≠ ⊥)
    (_hG : ∀ π π', x.gFrom (x.softBeliefUnder K hK ξ) π 0 =
      x.gFrom (x.softBeliefUnder K hK ξ) π' 0)
    (hGtop : x.gFrom (x.softBeliefUnder K hK ξ) (fun _ => uR) 0 ≠ ⊤)
    (_hGbot : x.gFrom (x.softBeliefUnder K hK ξ) (fun _ => uR) 0 ≠ ⊥)
    (hw : ∀ π, π ≠ (fun _ : Fin 1 => uR) →
      x.gen.E.weight π < x.gen.E.weight (fun _ => uR)) :
    ∃ r : TurnOutput U, x.SoftYields K hK ξ 0 (by norm_num) r := by
  apply x.exists_softYields K hK ξ 0 (by norm_num)
  · exact fun π => x.softFreeEnergy_ne_bot K hK ξ π 0
  · refine ⟨fun _ => uR, ?_, hFtop, hGtop⟩
    obtain ⟨u, hu⟩ := exists_ne uR
    have hne : (fun _ : Fin 1 => u) ≠ (fun _ => uR) := by
      intro hp
      exact hu (congrFun hp 0)
    exact lt_of_le_of_lt (x.gen.E.nonneg _) (hw (fun _ => u) hne)

#print axioms softYields_action_eq
#print axioms softYields_exists

end DarkTower.WarMachine.SelectsOfEqualScores
