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

/-! ## P1: independent judgment -/

theorem modelConforms_authorObservationCannotDecide :
    AuthorObservationCannotDecide ModelConforms := by
  intro c o hc hreceived
  obtain ⟨model, h⟩ := hc
  have hb := h.2.2.2.2.2.1
  unfold BoundaryValid at hb
  rw [hreceived] at hb
  exact hb.2.2.2.2.2.2.2.2.1

def sameJudgeObservation : ResidualObservation :=
  { obs (9/10) (by norm_num) (by norm_num) with judge := "author" }

def sameJudgeClick : LifecycleClickFacts :=
  { resolvedClick with received := .observed sameJudgeObservation }

theorem sameJudgeClick_not_conform : ¬ ModelConforms sameJudgeClick := by
  intro hc
  have h := modelConforms_authorObservationCannotDecide sameJudgeClick sameJudgeObservation hc rfl
  exact h.1 rfl

def assertedObservation : ResidualObservation :=
  { obs (9/10) (by norm_num) (by norm_num) with evidence := .authorAssertion }

def assertedClick : LifecycleClickFacts :=
  { resolvedClick with received := .observed assertedObservation }

theorem assertedClick_not_conform : ¬ ModelConforms assertedClick := by
  intro hc
  have h := modelConforms_authorObservationCannotDecide assertedClick assertedObservation hc rfl
  exact h.2 rfl

end DarkTower.WarMachine.LifecycleProperties
