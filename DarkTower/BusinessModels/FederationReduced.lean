/-
Copyright (c) 2026 Joseph Corneli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DarkTower.BusinessModels.FederationReducedModel

/-!
# The reduced causal model of the federation run: what follows from its equations

The definitions are generated from the parts that DiagramProver glues
(`FederationReducedModel`, from `futon3c.bizmodel.causal/reduced-parts`). This file proves
statements about that glued model. Three kinds of reasoning bear on one construction, and they
answer different questions:

* **Lean (this file):** what the equations entail, for every setting of the assumptions.
* **DiagramProver (`futon3c.diagramprover.causal`):** which parts own which variables, whether the
  parts glue, what the composite needs from outside when a part is left out, and counterfactuals
  by abduction, action and prediction on the glued model.
* **The market run (`futon3c.bizmodel.market`):** what the full simulation does. The reduced model
  gives the run's ending in 474 of 512 combinations of the nine two-way assumptions.

A theorem here is therefore not a statement about the run. `no_good_setting_hurts` is the worked
case: it holds of the reduced model, and the run contradicts the corresponding claim in 16 pairs
of runs (the deeper discount empties the fund in 12 pairs where the shallower one does not, and
migrating transaction history does so in 4; `futon3c.bizmodel.causal/monotone-counterexamples`,
pinned in `futon3c.bizmodel.causal-test`).
-/

namespace DarkTower.BusinessModels.FederationReduced

/-- A business moves exactly when history is migrated and there is one further inducement, or the
catalogue is migrated, the discount is the deeper one, and the team is believed. -/
theorem moves_closed_form (a : Assumptions) :
    moves a = ((a.migrate_history &&
        (a.migrate_catalogue || a.discount || a.credibility || a.consulting)) ||
      (a.migrate_catalogue && a.discount && (a.credibility || a.consulting))) := by
  rcases a with ⟨c, cr, d, mc, mh, sc, w⟩
  revert c cr d mc mh sc w
  decide

/-- The fund lasts exactly when the platform was paid for and someone moved, or consulting carries
the firm at the lower wage. -/
theorem survives_closed_form (a : Assumptions) :
    survives a = ((built a && moves a) || (a.consulting && !a.wage)) := by
  simp [survives, pays, carried, low_wage]

/-- A federation that pays its way lasts. -/
theorem pays_imp_survives (a : Assumptions) (h : pays a = true) : survives a = true := by
  simp [survives, h]

/-- Without the first platform the federation does not pay its way. -/
theorem not_built_not_pays (a : Assumptions) (h : built a = false) : pays a = false := by
  simp [pays, h]

/-- At the higher wage, consulting income does not carry the firm. -/
theorem high_wage_not_carried (a : Assumptions) (h : a.wage = true) : carried a = false := by
  simp [carried, low_wage, h]

/-- A firm that lasts without paying its way has consulting clients and the lower wage. -/
theorem lasting_without_paying (a : Assumptions) (hs : survives a = true) (hp : pays a = false) :
    a.consulting = true ∧ a.wage = false := by
  simpa [survives, hp, carried, low_wage] using hs

/-- In the reduced model no assumption at its better setting turns a fund that lasts into one that
does not. The better settings are `true` for every assumption except the wage. This is a property
of these equations and is false of the market run; see the module docstring. -/
theorem no_good_setting_hurts :
    ∀ c cr d mc mh sc w : Bool, survives ⟨c, cr, d, mc, mh, sc, w⟩ = true →
      survives ⟨true, cr, d, mc, mh, sc, w⟩ = true ∧
      survives ⟨c, true, d, mc, mh, sc, w⟩ = true ∧
      survives ⟨c, cr, true, mc, mh, sc, w⟩ = true ∧
      survives ⟨c, cr, d, true, mh, sc, w⟩ = true ∧
      survives ⟨c, cr, d, mc, true, sc, w⟩ = true ∧
      survives ⟨c, cr, d, mc, mh, true, w⟩ = true ∧
      survives ⟨c, cr, d, mc, mh, sc, false⟩ = true := by
  decide

/-- Migrating transaction history is neither necessary nor sufficient for the fund to last. -/
theorem history_neither_necessary_nor_sufficient :
    (∃ a : Assumptions, a.migrate_history = false ∧ survives a = true) ∧
    (∃ a : Assumptions, a.migrate_history = true ∧ survives a = false) :=
  ⟨⟨⟨true, false, false, false, false, false, false⟩, rfl, by decide⟩,
   ⟨⟨false, false, false, false, true, false, true⟩, rfl, by decide⟩⟩

end DarkTower.BusinessModels.FederationReduced
