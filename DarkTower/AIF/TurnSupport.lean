import DarkTower.AIF.Turn

/-! # Support agreement for ruled-out policies -/

namespace DarkTower.AIF

open DarkTower.WarMachine

namespace Trial

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
variable {T : ℕ} (x : Trial S O U T) (o : ℕ → O)

/-- A policy ruled out by perception also has infinite expected free energy. -/
theorem expectedFreeEnergy_eq_top_of_freeEnergy_eq_top (π : Policy U T) (t : ℕ) :
    x.freeEnergy o π t = (⊤ : EReal) → x.expectedFreeEnergy o π t = (⊤ : EReal) := by
  intro h
  have hn := (x.freeEnergy_eq_top_iff o π t).mp h
  unfold expectedFreeEnergy
  rw [hn]

variable [Fintype U]

theorem policyPrior_eq_zero_of_freeEnergy_eq_top
    (β : PolicyPrecision.PolicyTemperature) (t : ℕ)
    (π : Policy U T) (h : x.freeEnergy o π t = (⊤ : EReal)) :
    x.policyPrior o β t π = 0 := by
  have hG := x.expectedFreeEnergy_eq_top_of_freeEnergy_eq_top o π t h
  have hw : extendedPolicyWeight β x.gen.E (fun _ => 0)
      (fun p => x.expectedFreeEnergy o p t) π = 0 := by
    unfold extendedPolicyWeight
    simp only
    rw [hG, EReal.coe_mul_top_of_pos (PolicyPrecision.policyPrecision_pos β)]
    simp
  unfold policyPrior extendedPolicyPosterior
  rw [hw]
  simp

end Trial

namespace TurnExample

example : trial.expectedFreeEnergy obs (fun _ => false) 1 = ⊤ := by
  apply trial.expectedFreeEnergy_eq_top_of_freeEnergy_eq_top obs
  exact trial.freeEnergy_of_beliefUnder_none obs _ 1 false_ruledOut

end TurnExample

end DarkTower.AIF
