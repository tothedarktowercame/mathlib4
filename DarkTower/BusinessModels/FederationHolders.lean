/-
Copyright (c) 2026 Joseph Corneli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import DarkTower.BusinessModels.BenefitShape
import DarkTower.BusinessModels.FederationHoldersModel

/-!
# Who the federation run benefits and harms, in the reduced model

`BenefitShape` says what a benefit and a harm are: an act changes every holder's situation, and
is a benefit to a holder whose capability strictly grows and a harm to one who loses something
they could do. `FederationHoldersModel` (generated) tabulates what each holder of the first kind
of business can do before the federation's run and after it, the second as variables of the
reduced causal model. Here the two are joined: the run is an act in `BenefitShape`'s sense, and
the theorems say for which settings of the assumptions it is a benefit or a harm to whom.

In this model the run changes only what a holder can reach (the contract they are under, the fee
they pay, whether their provider or employer is still trading). Nobody's functioning changes, so
it is the identity throughout.

As with `FederationReduced`, these are statements about the reduced model. The market run agrees
with the tables in most combinations of assumptions and not all
(`futon3c.bizmodel.causal/reduced-who-fit`): the reduced model finds the businesses that moved
harmed in 72 of 512 combinations, and the run in 96. `futon3c.bizmodel.causal/lean-who-claims`
puts six of the theorems below to the runs: four hold in every run, and two are contradicted
(noted at each).
-/

namespace DarkTower.BusinessModels.FederationReduced

open BenefitShape

/-- A world in which each holder reaches exactly the outcomes the table marks. -/
def worldOf (can : Holder → Outcome → Bool) : World Holder Outcome Outcome :=
  fun h => { access := {o | can h o = true}, functioning := id }

/-- The world before the run. -/
def start : World Holder Outcome Outcome := worldOf canBefore

/-- The run as an act: afterwards each holder reaches what `canAfter` marks. Functioning is left
as it was. -/
def run (a : Assumptions) : Act Holder Outcome Outcome :=
  fun w h => { w h with access := {o | canAfter a h o = true} }

/-- The run harms a holder exactly when the tables show an outcome held before and not after. -/
theorem harms_iff (a : Assumptions) (h : Holder) :
    Harms (run a) start h ↔ ∃ o, canBefore h o = true ∧ canAfter a h o = false := by
  simp [Harms, run, start, worldOf, Holding.capability]

/-- The run benefits a holder exactly when everything held before is held after, and something
more. -/
theorem benefits_iff (a : Assumptions) (h : Holder) :
    Benefits (run a) start h ↔
      (∀ o, canBefore h o = true → canAfter a h o = true) ∧
        ∃ o, canAfter a h o = true ∧ canBefore h o = false := by
  simp [Benefits, run, start, worldOf, Holding.capability, Set.ssubset_def, Set.subset_def]

instance (a : Assumptions) (h : Holder) : Decidable (Harms (run a) start h) :=
  decidable_of_iff _ (harms_iff a h).symm

instance (a : Assumptions) (h : Holder) : Decidable (Benefits (run a) start h) :=
  decidable_of_iff _ (benefits_iff a h).symm

/-! ### Each holder -/

/-- The table has a row for the businesses that moved whether or not any did, so statements about
them carry the condition that some business moved (`Holder.exists`).

Where businesses moved, they are harmed exactly when the fund does not last: they then have no
provider, where before they had one. -/
theorem mover_harmed_iff :
    ∀ c cr d mc mh sc w : Bool, let a : Assumptions := ⟨c, cr, d, mc, mh, sc, w⟩
      Holder.exists a .mover = true → (Harms (run a) start .mover ↔ survives a = false) := by
  decide

/-- And benefited exactly when the co-op has clients and is trading at the end: they can now
leave, take their records, and pay less. -/
theorem mover_benefits_iff :
    ∀ c cr d mc mh sc w : Bool, let a : Assumptions := ⟨c, cr, d, mc, mh, sc, w⟩
      Benefits (run a) start .mover ↔ working a = true := by
  decide

/-- Where there are businesses that moved, they are harmed exactly when they are stranded. -/
theorem stranded_iff_mover_harmed :
    ∀ c cr d mc mh sc w : Bool, let a : Assumptions := ⟨c, cr, d, mc, mh, sc, w⟩
      stranded a = true ↔ (Holder.exists a .mover = true ∧ Harms (run a) start .mover) := by
  decide

/-- In the reduced model a business is stranded only at the higher wage and the smaller starting
cash: the platform could not be paid for. The run contradicts this in 24 of 512 combinations,
where businesses are stranded at the lower wage or the larger cash
(`futon3c.bizmodel.causal/lean-who-claims`). -/
theorem stranded_needs_high_wage_and_low_cash (a : Assumptions) (h : stranded a = true) :
    a.wage = true ∧ a.start_cash = false := by
  rcases a with ⟨c, cr, d, mc, mh, sc, w⟩
  revert c cr d mc mh sc w
  decide

/-- A business that stayed is never harmed, and gains exactly when its provider cuts the fee. -/
theorem stayer_never_harmed :
    ∀ c cr d mc mh sc w : Bool, ¬ Harms (run ⟨c, cr, d, mc, mh, sc, w⟩) start .stayer := by
  decide

theorem stayer_benefits_iff :
    ∀ c cr d mc mh sc w : Bool, let a : Assumptions := ⟨c, cr, d, mc, mh, sc, w⟩
      Benefits (run a) start .stayer ↔ fee_cut a = true := by
  decide

/-- The provider never benefits, and is harmed exactly when a business moves. -/
theorem provider_never_benefits :
    ∀ c cr d mc mh sc w : Bool, ¬ Benefits (run ⟨c, cr, d, mc, mh, sc, w⟩) start .provider := by
  decide

theorem provider_harmed_iff :
    ∀ c cr d mc mh sc w : Bool, let a : Assumptions := ⟨c, cr, d, mc, mh, sc, w⟩
      Harms (run a) start .provider ↔ moves a = true := by
  decide

/-- Members of the co-op and of the platform team start with nothing in this model, so the run
cannot harm them. That is a limit of the model (it does not say what they did for a living
before), not a finding about them. -/
theorem member_never_harmed (a : Assumptions) :
    ¬ Harms (run a) start .member ∧ ¬ Harms (run a) start .team := by
  constructor <;> · rw [harms_iff]; rintro ⟨o, ho, -⟩; cases o <;> cases ho

/-! ### One holder against another -/

/-- Whoever gains among the businesses and the co-op's members, the provider is harmed. -/
theorem gain_harms_provider :
    ∀ c cr d mc mh sc w : Bool, let a : Assumptions := ⟨c, cr, d, mc, mh, sc, w⟩
      (Benefits (run a) start .mover ∨ Benefits (run a) start .stayer ∨
        Benefits (run a) start .member) → Harms (run a) start .provider := by
  decide

/-- The platform team can gain with nobody harmed: the consultancy carries the firm and no
business has moved. -/
theorem team_can_gain_alone :
    ∃ a : Assumptions, Benefits (run a) start .team ∧
      ∀ h, Holder.exists a h = true → ¬ Harms (run a) start h :=
  ⟨⟨true, false, false, false, false, false, false⟩, by decide⟩

/-- The businesses that moved and the co-op's members gain together or not at all. -/
theorem mover_and_member_gain_together :
    ∀ c cr d mc mh sc w : Bool, let a : Assumptions := ⟨c, cr, d, mc, mh, sc, w⟩
      Benefits (run a) start .mover ↔ Benefits (run a) start .member := by
  decide

/-- Members are paid above the base wage only where the starting cash was the larger amount. -/
theorem members_above_needs_cash (a : Assumptions) (h : members_above a = true) :
    a.start_cash = true := by
  rcases a with ⟨c, cr, d, mc, mh, sc, w⟩
  revert c cr d mc mh sc w
  decide

/-- The higher wage never turns a harm to the businesses that moved into a benefit, and at the
smaller starting cash it turns every benefit to them into a harm. -/
theorem higher_wage_strands_at_low_cash :
    ∀ c cr d mc mh : Bool,
      Benefits (run ⟨c, cr, d, mc, mh, false, false⟩) start .mover →
        Harms (run ⟨c, cr, d, mc, mh, false, true⟩) start .mover := by
  decide

/-! ### The businesses as a population (`BenefitShape`, draft 7) -/

/-- What the holders can do at the end, as sets. -/
def canEnd (a : Assumptions) (h : Holder) : Set Outcome := (run a start h).capability

/-- The businesses of the first kind. -/
def businesses : Set Holder := {.mover, .stayer}

theorem mem_canEnd (a : Assumptions) (h : Holder) (o : Outcome) :
    o ∈ canEnd a h ↔ canAfter a h o = true := by
  simp [canEnd, run, start, worldOf, Holding.capability]

/-- Leaving at a month's notice is never the capability of the businesses as a population: those
that stayed are still under the provider's term. It has a witness whenever the co-op is trading.
The table assumes some business always stays; in 36 of 512 combinations the run has every
business of the first kind move, and there the population does hold it. -/
theorem leave_never_held (a : Assumptions) :
    ¬ Population.Held (canEnd a) businesses .leave := by
  intro h
  have := h .stayer (by simp [businesses])
  rw [mem_canEnd] at this
  cases this

theorem leave_witnessed_iff (a : Assumptions) :
    Population.Witnessed (canEnd a) businesses .leave ↔ working a = true := by
  constructor
  · rintro ⟨m, hm, ho⟩
    rw [mem_canEnd] at ho
    rcases hm with rfl | rfl
    · exact ho
    · cases ho
  · intro h
    exact ⟨.mover, by simp [businesses], (mem_canEnd a _ _).2 h⟩

/-- Paying less is the one gain that reaches every business, those that stayed included: it is
the population's capability exactly when the co-op is trading and the provider has cut its fee. -/
theorem payLess_held_iff (a : Assumptions) :
    Population.Held (canEnd a) businesses .payLess ↔ working a = true := by
  constructor
  · intro h
    exact (mem_canEnd a _ _).1 (h .mover (by simp [businesses]))
  · intro h m hm
    rw [mem_canEnd]
    rcases hm with rfl | rfl
    · exact h
    · simpa [canAfter, fee_cut] using h

end DarkTower.BusinessModels.FederationReduced
