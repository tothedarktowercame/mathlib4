import DarkTower.WarMachine.LifecycleClickModel

/-! # Lifecycle adapter properties

The six build-plan properties are proved for the current model-bearing adapter
rule. This module is theorem-only: no live click or runtime data is read.
-/

namespace DarkTower.WarMachine.LifecycleProperties

open DarkTower.WarMachine
open DarkTower.WarMachine.LiveField
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurn.Examples
open DarkTower.WarMachine.LifecycleClickModel

def ModelConforms (c : LifecycleClickFacts) : Prop :=
  ∃ model, ModelAdapterConsistent ⟨c, model⟩

/-! ## P6: live field -/

theorem modelConforms_runsAgainstLiveField :
    ConformingClickRunsAgainstLiveField ModelConforms := by
  intro c hc
  obtain ⟨model, h⟩ := hc
  exact h.2.1

def badLiveClick : LifecycleClickFacts :=
  { resolvedClick with liveClick := LiveField.Examples.selectedForeign }

theorem badLiveClick_not_conform : ¬ ModelConforms badLiveClick := by
  rintro ⟨model, h⟩
  exact LiveField.Examples.selected_foreign_refused h.2.1

end DarkTower.WarMachine.LifecycleProperties
