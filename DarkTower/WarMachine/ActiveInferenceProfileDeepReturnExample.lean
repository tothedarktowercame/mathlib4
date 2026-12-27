import DarkTower.WarMachine.ActiveInferenceProfileDeepReturn

/-!
# Why the requested concrete deep-profile return instance cannot exist

`ActiveInferenceProfileDeep` requires its action transition both to come from
strictly positive concentration counts and to equal `cascadeStep`.  The former
has full support.  The latter includes the empty coherent unit, whose
transition is the identity and therefore has structural zeros whenever the
state carrier has two distinct states.  This file proves the contradiction;
it is why no concrete `ReturnOccurrenceSemantics` instance over `Bool` (or any
other nontrivial `V`) can be constructed for the profile as currently typed.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.AIF.Cascade
open DarkTower.AIF.PolicyPrecision

universe u

namespace ActiveInferenceProfileDeepReturnExample

theorem actionModel_B_pos
    {S₃ O₃ U₃ S₂ U₂ O₁ V I : Type*} {T₃ T₂ T₁ : ℕ}
    [Fintype S₃] [DecidableEq S₃] [Fintype O₃] [DecidableEq O₃]
    [Fintype U₃] [DecidableEq U₃] [Fintype S₂] [DecidableEq S₂]
    [Fintype U₂] [DecidableEq U₂] [Fintype O₁] [DecidableEq O₁]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Nonempty S₂] [Nonempty (HandedOver V I)] [Nonempty (Finset V)] [Nonempty O₁]
    (p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁)
    (u : Finset I) (s s' : Finset V) :
    0 < (p.actionCounts.trial p.actionBeta p.actionLengthPositive).gen.model.B u s s' := by
  change 0 < p.actionCounts.b u s s' / ∑ z, p.actionCounts.b u s z
  exact div_pos (p.actionCounts.b_pos u s s')
    (Finset.sum_pos (fun z _ => p.actionCounts.b_pos u s z) Finset.univ_nonempty)

theorem no_nontrivial_action_state_profile
    {S₃ O₃ U₃ S₂ U₂ O₁ V I : Type*} {T₃ T₂ T₁ : ℕ}
    [Fintype S₃] [DecidableEq S₃] [Fintype O₃] [DecidableEq O₃]
    [Fintype U₃] [DecidableEq U₃] [Fintype S₂] [DecidableEq S₂]
    [Fintype U₂] [DecidableEq U₂] [Fintype O₁] [DecidableEq O₁]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Nonempty S₂] [Nonempty (HandedOver V I)] [Nonempty (Finset V)] [Nonempty O₁]
    (p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ V I T₃ T₂ T₁)
    (s s' : Finset V) (hne : s' ≠ s) : False := by
  have hpos := actionModel_B_pos p (∅ : Finset I) s s'
  rw [p.actionTransition] at hpos
  have hnone : actionsNow p.squares (∅ : Finset I) s = ∅ := by
    apply Finset.Subset.antisymm
    · exact actionsNow_subset p.squares ∅ s
    · exact Finset.empty_subset _
  rw [cascadeStep_of_none p.squares ∅ hnone s'] at hpos
  simp [hne] at hpos

theorem no_bool_action_profile
    {S₃ O₃ U₃ S₂ U₂ O₁ I : Type*} {T₃ T₂ T₁ : ℕ}
    [Fintype S₃] [DecidableEq S₃] [Fintype O₃] [DecidableEq O₃]
    [Fintype U₃] [DecidableEq U₃] [Fintype S₂] [DecidableEq S₂]
    [Fintype U₂] [DecidableEq U₂] [Fintype O₁] [DecidableEq O₁]
    [Fintype I] [DecidableEq I]
    [Nonempty S₂] [Nonempty (HandedOver Bool I)] [Nonempty (Finset Bool)] [Nonempty O₁]
    (p : ActiveInferenceProfileDeep S₃ O₃ U₃ S₂ U₂ O₁ Bool I T₃ T₂ T₁) : False := by
  exact no_nontrivial_action_state_profile p ∅ {true} (by simp)

end ActiveInferenceProfileDeepReturnExample
end DarkTower.WarMachine
