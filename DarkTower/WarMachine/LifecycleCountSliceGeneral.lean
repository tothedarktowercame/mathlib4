import DarkTower.WarMachine.LifecycleCountSliceInstance

/-! # The count slice with learned tables, and the operator as a second instrument

**Statements only, for review (2026-12-23; packet LR-c).** Joe, 2026-12-23:
the first clicks run with learning on (every learning rate 1), and the slice
is to match the literature on evidence from more than one source (Da Costa
et al. 2020, eq. (21) and appendix A.3). This file defines the general input
and the new seed, proves what is immediate, and states the rest as
`Prop`-valued definitions or as prose under "Owed".

## 1. Learned tables as input

After one click the generic learning step (`Concentrations.learnFrom`) has
moved the a, b, d and e counts. The result is a `Concentrations` and is not a
`SliceCounts`: the learned likelihood is no longer instrument × cost, the two
not-probed columns can differ, and the habit is no longer uniform. So the
slice's input is any `Concentrations` on the slice's numbered types
(`SliceTables`), and `SliceCounts` is the declared value of the first one.

* `generalTrial`: the count trial of any `SliceTables`, first-state belief
  handed down. `trial_eq_generalTrial`: the seed's trial is this trial.
* G1 `GeneralInstance`: the stock run record of a general trial is valid, for
  any forgetting rates and learning rate, whenever some policy has positive
  habit weight. Proved by `generalInstance`, which generalises
  `exists_valid_runRecord` without assuming any seed table.
* Seed-only results stay seed-only. `aCount_notProbed_shared`, the step-1
  formula that reads the handed prior, and the closed forms in
  `LifecycleCountSliceEFE` hold for `concentrations counts`. They are not
  claimed for learned tables (LR-b flags 1 and 2).

## 2. The operator as the instrument of a return

The slice already has two actions and one hidden claim truth. Under
`attempt` the reading comes from the replay instrument. Under
`returnToOperator` the seed gives every reading the count `leak`: a return
observes nothing about the claim. The second source of evidence is the
operator's answer to the request a return carries. It needs no new
observation type and no second record kind:

* a reading received in a **not-probed** state is the operator's answer
  (`passingWitness`: the operator says the claim holds; `recordedMismatch`:
  the operator says it does not), and `none` is "no answer yet";
* the seed `aCountOperator` gives those cells
  `operator truth value * returnCost cost * answered` and the no-answer cell
  `returnCost cost * unanswered`, in place of `leak` and `returnCost cost`.

Each action then has its own instrument, and both bear on the same claim
truth. A click still takes one action, so within one click there is one
source. The sources meet through the claim belief carried between clicks:
the prior of a return click on a residual contains what replay clicks on it
showed, and the learning step credits the operator's column with a posterior
formed from that prior, and conversely.

The several-kinds record (`KindsRecordOfRun.record_kindsValid`) was
considered (LR-b2). It brings a separate record type, per-kind precision and
receipt masks. The form here stays inside the ordinary record, at the cost
that the operator's answer and the replay reading are never received in the
same step.

## Declared

* **The names `passingWitness` and `recordedMismatch` are reused** for the
  operator's two answers. `ResidualObservation.evidence = .externalJudgment`
  says which source a reading came from. A rename of `ObservationValue` to
  source-neutral names is owed if this form is accepted.
* **An unanswered return** is the observation `(none, cost)`, as today.
* **B and D are learned by the generic step** like A and E; the slice does
  not hold them fixed. The record's learning clause covers a, c, d and e.

## Owed, not yet stated formally

* G2. **The next click reads what this click learned.** For a valid record of
  `generalTrial c`, the next click's `SliceTables` is
  `c.learnFrom η hη r` after forgetting at `ρ`, and its `aBefore`, `cBefore`,
  `dBefore`, `eBefore` equal the previous record's `aAfter`, `cAfter`,
  `dAfter`, `eAfter` (`TrialRecord.Carries`).
* G3. **Rule change in `LifecycleClickModel`.** Today the rule has no place
  for a reading on a return: `RuledClauses` (`LifecycleClickModel.lean:109-119`)
  speaks of a return only through `.nothing` and `.operatorReturn`, and the
  adapter keeps the claim belief unchanged on a return. With the operator as an instrument: a
  return click may receive `.observed o` with
  `o.evidence = .externalJudgment _`, and in every case the retained
  after-belief is the claim-truth share of the trial's own generic update, as
  `count_modelTransition` already says for an attempt. This also settles the
  unproved return instance: the adapter no longer says "unchanged" where the
  generic belief moves.
* G4. **The return instance.** `exists_count_instance` for a return click,
  answered and unanswered.
* G5. **A return is informative under the operator seed**: with
  `answered > 0` and an operator table that separates the two truths, the
  information gain of `returnToOperator` is strictly positive for a prior
  strictly between 0 and 1. Under the old seed it is zero up to leak.
-/

namespace DarkTower.WarMachine.LifecycleCountSliceGeneral

open scoped BigOperators
open DarkTower.AIF DarkTower.WarMachine
open DarkTower.WarMachine.LifecycleTurn
open DarkTower.WarMachine.LifecycleTurnModel
open DarkTower.WarMachine.LifecycleCountSlice
open DarkTower.WarMachine.LifecycleCountSliceInstance

/-- The slice's input: any count tables on the slice's numbered types. -/
abbrev SliceTables := Concentrations (Fin StateN) (Fin ObservationN) (Fin ActionN) 1

/-- The one-step trial of any slice tables, first-state belief handed down. -/
noncomputable def generalTrial (c : SliceTables) (β : PolicyPrecision.PolicyTemperature)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    Trial (Fin StateN) (Fin ObservationN) (Fin ActionN) 1 :=
  c.trialOf β (by norm_num) (some (handedPrior b hb0 hb1))

/-- **The seed's trial is the general trial of the seed's tables.** -/
theorem trial_eq_generalTrial (counts : SliceCounts)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    trial counts β b hb0 hb1 = generalTrial (concentrations counts) β b hb0 hb1 := rfl

/-- G1. A general slice trial has a valid stock run record, for any
forgetting and learning rates, given one policy of positive habit weight. -/
def GeneralInstance : Prop :=
  ∀ (c : SliceTables) (β : PolicyPrecision.PolicyTemperature)
    (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η),
    (∃ π, 0 < c.e.weight π) →
    ∃ (r : StoppedRun (generalTrial c β b hb0 hb1) (fun _ => (1 : ℝ) ≤ 0))
      (out : Fin 1 → TurnOutput (Fin ActionN)),
      (c.runRecord (hd := some (handedPrior b hb0 hb1))
        β (by norm_num) policyEquiv (f := fun _ => 1) (χ := 0) r out
        ρ η hη).Valid 0

/-- Positive A counts give an initial posterior for any observation stream
and either policy, without identifying that posterior with the handed prior. -/
theorem general_initial_belief_exists (c : SliceTables)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (obs : ℕ → Fin ObservationN) (π : Policy (Fin ActionN) 1) :
    ∃ q, (generalTrial c β b hb0 hb1).beliefUnder obs π 0 = some q := by
  exact Option.isSome_iff_exists.mp
    ((generalTrial c β b hb0 hb1).beliefUnder_isSome_of_pos obs
      (c.trial_A_pos (hd := some (handedPrior b hb0 hb1)) β (by norm_num)) π 0)

/-- Positive A and C counts make the stock step-zero G finite. -/
theorem general_expectedFreeEnergy_ne_top (c : SliceTables)
    (β : PolicyPrecision.PolicyTemperature) (b : ℚ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (obs : ℕ → Fin ObservationN) (π : Policy (Fin ActionN) 1) :
    (generalTrial c β b hb0 hb1).expectedFreeEnergy obs π 0 ≠ ⊤ := by
  let x := generalTrial c β b hb0 hb1
  have hC : ∀ τ, τ ≤ 1 → ∀ o, 0 < x.gen.C.mass τ o := by
    intro τ hτ
    exact (c.trial_C (hd := some (handedPrior b hb0 hb1)) β (by norm_num) τ hτ).1
  change x.expectedFreeEnergy obs π (0 : Fin 2).val ≠ ⊤
  exact (x.expectedFreeEnergy_ne_top_iff policyEquiv obs (0 : Fin 2) hC π).mpr
    (Option.isSome_iff_exists.mpr (general_initial_belief_exists c β b hb0 hb1 obs π))

/-- The stock stopped-run record of a general slice trial is valid. -/
theorem generalInstance : GeneralInstance := by
  intro c β b hb0 hb1 ρ η hη hE
  let x := generalTrial c β b hb0 hb1
  let obs := observations .low .passingWitness .low
  have hlive := hE
  obtain ⟨π, hπ⟩ := hlive
  obtain ⟨q, hq⟩ := general_initial_belief_exists c β b hb0 hb1 obs π
  have hF : x.freeEnergy obs π 0 ≠ ⊤ :=
    x.freeEnergy_ne_top_of_beliefUnder_some obs π 0 hq
  have hG : x.expectedFreeEnergy obs π 0 ≠ ⊤ :=
    general_expectedFreeEnergy_ne_top c β b hb0 hb1 obs π
  have hhabit : 0 < x.gen.E.weight π := hπ
  obtain ⟨turn, hturn⟩ := x.exists_yields obs 0 (by norm_num) ⟨π, hhabit, hF, hG⟩
  let stopped : StoppedRun x (fun _ => (1 : ℝ) ≤ 0) :=
    { obs := obs
      halt :=
        { stop := 1
          stop_le := le_rfl
          turn := fun _ _ => turn
          stopTemperature := x.betaPrior
          yields := by
            intro t ht
            have ht0 : t = 0 := by omega
            subst t
            exact (x.softYields_point obs 0 (by norm_num) turn).mpr hturn
          settled := (x.settledFrom_last_iff _ _ _).mpr rfl
          not_before := by intros; norm_num
          met := by intros; omega } }
  let out : Fin 1 → TurnOutput (Fin ActionN) := fun _ => turn
  have hagree : stopped.halt.Agrees out := by
    intro t ht
    rfl
  exact ⟨stopped, out, c.runRecord_valid (hd := some (handedPrior b hb0 hb1))
    β (by norm_num) policyEquiv (f := fun _ => 1) (χ := 0) stopped out
    ρ η hη hagree hE⟩

/-! ## The operator seed -/

/-- Positive seeds for the operator's answers to a return. -/
structure OperatorCounts where
  /-- The operator's answer given the claim's truth. -/
  operator : ClaimTruth → ObservationValue → ℝ
  operator_pos : ∀ truth value, 0 < operator truth value
  /-- Count for a return that is answered. -/
  answered : ℝ
  answered_pos : 0 < answered
  /-- Count for a return with no answer yet. -/
  unanswered : ℝ
  unanswered_pos : 0 < unanswered

/-- Likelihood counts with the operator as the instrument of a return. The
probed cells are those of `aCount`. -/
def aCountOperator (counts : SliceCounts) (op : OperatorCounts) :
    SliceObservation → SliceState → ℝ
  | (some value, cost), (truth, .notProbed) =>
      op.operator truth value * counts.returnCost cost * op.answered
  | (none, cost), (_, .notProbed) => counts.returnCost cost * op.unanswered
  | observation, (truth, .probed) => aCount counts observation (truth, .probed)

/-- **The probed cells are unchanged**: the operator seed differs from
`aCount` only in the not-probed columns. -/
theorem aCountOperator_probed (counts : SliceCounts) (op : OperatorCounts)
    (observation : SliceObservation) (truth : ClaimTruth) :
    aCountOperator counts op observation (truth, .probed) =
      aCount counts observation (truth, .probed) := by
  rcases observation with ⟨value, cost⟩
  cases value <;> rfl

theorem aCountOperator_pos (counts : SliceCounts) (op : OperatorCounts)
    (observation : SliceObservation) (state : SliceState) :
    0 < aCountOperator counts op observation state := by
  rcases observation with ⟨value, cost⟩
  rcases state with ⟨truth, probe⟩
  cases probe with
  | probed =>
      rw [aCountOperator_probed]
      exact aCount_pos counts _ _
  | notProbed =>
      cases value with
      | none => exact mul_pos (counts.returnCost_pos cost) op.unanswered_pos
      | some value =>
          exact mul_pos (mul_pos (op.operator_pos truth value) (counts.returnCost_pos cost))
            op.answered_pos

/-- **The not-probed columns now differ between the two truths** wherever the
operator's table does: an answered return is evidence about the claim. -/
theorem aCountOperator_notProbed_ratio (counts : SliceCounts) (op : OperatorCounts)
    (value : ObservationValue) (cost : CostBucket) :
    aCountOperator counts op (some value, cost) (.holds, .notProbed) *
        op.operator .fails value =
      aCountOperator counts op (some value, cost) (.fails, .notProbed) *
        op.operator .holds value := by
  simp only [aCountOperator]
  ring

/-- The seed tables with the operator as the return instrument: `concentrations`
with the likelihood counts replaced. -/
noncomputable def operatorConcentrations (counts : SliceCounts) (op : OperatorCounts) :
    SliceTables :=
  { concentrations counts with
    a := ⟨fun o s => aCountOperator counts op (observationEquiv.symm o) (stateEquiv.symm s),
      fun _ _ => aCountOperator_pos counts op _ _⟩ }

end DarkTower.WarMachine.LifecycleCountSliceGeneral
