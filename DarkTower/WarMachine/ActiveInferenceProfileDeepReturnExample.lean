import DarkTower.WarMachine.ActiveInferenceProfileDeepReturn

/-!
# Regression: exact cascade transitions cannot come from positive counts

This defect was found here on 2026-12-27. The profile now specifies positive
leaky starting counts rather than exact transition equality. The theorem below
retains the regression fact independently of the repaired profile record.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.AIF.Cascade
open DarkTower.AIF.PolicyPrecision

universe u

namespace ActiveInferenceProfileDeepReturnExample

theorem actionModel_B_pos
    {O₁ V I : Type*} {T₁ : ℕ}
    [Fintype O₁] [DecidableEq O₁]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Nonempty (Finset V)] [Nonempty O₁]
    (c : Concentrations (Finset V) O₁ (Finset I) T₁)
    (β : PolicyTemperature) (hT : 0 < T₁)
    (u : Finset I) (s s' : Finset V) :
    0 < (c.trial β hT).gen.model.B u s s' := by
  change 0 < c.b u s s' / ∑ z, c.b u s z
  exact div_pos (c.b_pos u s s')
    (Finset.sum_pos (fun z _ => c.b_pos u s z) Finset.univ_nonempty)

theorem no_concentrations_exact_cascadeStep
    {O₁ V I : Type*} {T₁ : ℕ}
    [Fintype O₁] [DecidableEq O₁]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Nonempty (Finset V)] [Nonempty O₁]
    (squares : I → DoubleSquare V)
    (c : Concentrations (Finset V) O₁ (Finset I) T₁)
    (β : PolicyTemperature) (hT : 0 < T₁)
    (heq : (c.trial β hT).gen.model.B = cascadeStep squares)
    (s s' : Finset V) (hne : s' ≠ s) : False := by
  have hpos := actionModel_B_pos c β hT (∅ : Finset I) s s'
  rw [heq] at hpos
  have hnone : actionsNow squares (∅ : Finset I) s = ∅ := by
    apply Finset.Subset.antisymm
    · exact actionsNow_subset squares ∅ s
    · exact Finset.empty_subset _
  rw [cascadeStep_of_none squares ∅ hnone s'] at hpos
  simp [hne] at hpos

end ActiveInferenceProfileDeepReturnExample
end DarkTower.WarMachine
