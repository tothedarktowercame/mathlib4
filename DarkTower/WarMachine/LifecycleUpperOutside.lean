import DarkTower.WarMachine.LifecycleUpperOperator
import DarkTower.WarMachine.LifecycleUpperTransitions
import DarkTower.AIF.OutsideKindRecordOfRun

/-! O3: the optional outside continuation and raw record instantiated at the
lifecycle click. The outside receipt is supplied to the run; its adapter
provenance and the resulting lifecycle belief are separate obligations. -/
namespace DarkTower.WarMachine.LifecycleUpperOutside

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped BigOperators
open DarkTower.AIF DarkTower.AIF.PolicyPrecision
open LifecycleUpper LifecycleUpperOperator LifecycleClickLevel LifecycleClickTransitions
open LifecycleClickModel LifecycleCountSlice LifecycleCountSliceGeneral LifecycleTurn
open OutsideKindEnactedB OutsideKindRecord

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [DecidableEq M]

local instance : Nonempty (UpperState ι) := ⟨Classical.choice ‹Nonempty ι›, fun _ => .holds⟩
local instance : Nonempty (UpperObservation ι) := ⟨Classical.choice ‹Nonempty ι›, .holds, false⟩
local instance : Nonempty (OperatorOutcome ι) := ⟨Classical.choice ‹Nonempty ι›, .holds⟩
local instance : NeZero (UpperStateN ι) := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩

abbrev ReplyN (ι : Type) [Fintype ι] := Fintype.card (OperatorOutcome ι)
local instance : NeZero (ReplyN ι) := ⟨Fintype.card_ne_zero⟩

abbrev WholeN (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Fintype.card (Joint (UpperObservationN ι) (ReplyN ι))
local instance : NeZero (WholeN ι) := ⟨Fintype.card_ne_zero⟩

noncomputable def whole (ι : Type) [Fintype ι] [DecidableEq ι] :
    Fin (WholeN ι) ≃ Joint (UpperObservationN ι) (ReplyN ι) := (Fintype.equivFin _).symm

noncomputable def linkedAForget : ForgetRate := ⟨9 / 10, by norm_num, by norm_num⟩

noncomputable def declaredRates : KindForgetRates Bool := ⟨fun m => if m then linkedAForget else .one, fun _ => .one⟩

variable (P : LifecycleUpperTransitions.Setup ι M Bn)

noncomputable def seedB : RawB (Fin (UpperStateN ι)) (Fin (UpperActionN ι)) where
  b := fun u s s' => bCount P.counts ((Fintype.equivFin ι).symm u)
    ((Fintype.equivFin (UpperState ι)).symm s) ((Fintype.equivFin (UpperState ι)).symm s')
  pos := fun _ _ _ => (countsPositive P.counts P.field).1 _ _ _

noncomputable def outcomeNumbering :
    ∀ m, Outcomes (UpperObservationN ι) (ReplyN ι) m ≃ Two (UpperObservation ι) (OperatorOutcome ι) m
  | true => (Fintype.equivFin _).symm
  | false => (Fintype.equivFin _).symm

noncomputable def seedAC (seed : OperatorSeed) :
    KindCounts (Fin (UpperStateN ι)) (Outcomes (UpperObservationN ι) (ReplyN ι)) where
  a := fun m s o => (upperKindCounts P.counts P.field seed).a m
    ((Fintype.equivFin (UpperState ι)).symm s) (outcomeNumbering m o)
  a_pos := fun _ _ _ => (upperKindCounts P.counts P.field seed).a_pos _ _ _
  c := fun m o => (upperKindCounts P.counts P.field seed).c m (outcomeNumbering m o)
  c_pos := fun _ _ => (upperKindCounts P.counts P.field seed).c_pos _ _

/-- The execution data from BL-2E, indexed by this click and this stock record.
The action numbering is the same as `LifecycleUpperTransitions.chosen`. -/
structure Execution {c : SliceTables} {h : HandedDown (Fin StateN)}
    (r : ClickRun c P.lowerβ h) (q : ClickRecLevel.Rec) (u : Fin (UpperActionN ι)) where
  record : ClickRecord
  stored : record.trialRecord = q
  step : record.step = 1
  index : record.actionIndex = id
  boundary : BoundaryValid record.facts
  represents : ModelRecordRepresentsTrial (c.trialOf P.lowerβ Nat.one_pos (some h))
    (fun t p => stateEquiv (t, p)) (fun v k => observationEquiv (v, k)) actionEquiv record
  worked : ClickWorksOnChosen P.field ((Fintype.equivFin ι).symm u) record.facts

/-- Read both enactments through the same actual lower record, then identify
its unique upper candidate by the declared no-aliasing premise. -/
theorem execution_tie {c : SliceTables} {h : HandedDown (Fin StateN)}
    {r : ClickRun c P.lowerβ h} {q : ClickRecLevel.Rec} {u : Fin (UpperActionN ι)}
    (hq : P.lowerRecorded.Records r q) (E : Execution P r q u)
    (identifies : Function.Injective P.field.residual) :
    r.output.action = actionEquiv (selectedSliceAction E.record.facts.enactedAction) ∧
    E.record.facts.enactedAction.residual = P.field.residual ((Fintype.equivFin ι).symm u) ∧
    ∀ i, P.field.residual i = E.record.facts.enactedAction.residual → Fintype.equivFin ι i = u := by
  have he := (congrArg LifecycleAction.residual E.boundary.2.2.1.symm).trans E.worked
  refine ⟨output_action_eq_enacted r P.lowerρ P.lowerη P.lowerη_nonneg E.record
    (E.stored.trans hq) E.step E.index E.boundary E.represents, he, ?_⟩
  intro i hi
  rw [identifies (hi.trans he), Equiv.apply_symm_apply]

variable (d : Fin (UpperStateN ι) → ℝ) (d_pos : ∀ s, 0 < d s)
  (habit : Habit (Policy (Fin (UpperActionN ι)) 1)) (replyPrior : Belief (Fin (ReplyN ι)))

noncomputable abbrev setup : Setup P.lower (Fin (UpperObservationN ι)) (Fin (ReplyN ι))
    (Fin (UpperStateN ι)) (Fin (UpperActionN ι)) (Fin (UpperObservationN ι)) where
  link := upperLink ι P.counts
  outsidePrior := replyPrior
  fixed := (upperTables P.counts P.field d d_pos habit).model
  habit := habit
  β := P.β
  ηAC := P.η
  hηAC := P.hη
  ρAC := declaredRates
  ηB := P.η
  hηB := P.hη
  ωB := P.ρ.b
  test := fun p => P.score p ≤ P.bound
  lowerRecords := ClickRecLevel
  recording := P.lowerRecorded
  ground := fun r q u => Nonempty (Execution P r q u) ∧ Function.Injective P.field.residual

noncomputable def initial (seed : OperatorSeed) (c : SliceTables) :
    State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι)) (Fin (UpperObservationN ι)) (Fin (ReplyN ι)) :=
  ((seedAC P seed, seedB P), c)

variable {P d d_pos habit replyPrior}

variable {c : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι)) (Fin (UpperObservationN ι)) (Fin (ReplyN ι))}
  {h : HandedDown (Fin (UpperStateN ι))} (R : Run (setup P d d_pos habit replyPrior) c h)

open OutsideKindRecordOfRun

/-- Make a run from actual clicks and their execution correspondence. The
step-one stock record and transition statistic are computed, not supplied
as independent choices. No execution witness is needed at stop zero. -/
noncomputable def runOfExecution (stock : StockRun (setup P d d_pos habit replyPrior) c h)
    (identifies : Function.Injective P.field.residual)
    (execution : ∀ ht : 0 < stock.halt.stop,
      Execution P (stock.run 1 ht).1 ((stock.run 1 ht).1.record P.lowerρ P.lowerη P.lowerη_nonneg)
        (stock.halt.turn 0 ht).action) : Run (setup P d d_pos habit replyPrior) c h where
  stock := stock
  stepOneRecord := fun ht => ⟨_, rfl, ⟨execution ht⟩, identifies⟩
  stat := expectedStat stock
  stat_eq := rfl

/-- Upper E is a supplied live habit, not chosen or trained by this setup. -/
theorem hasHabit (hE : ∃ π, 0 < habit.weight π) : HasHabit (K := setup P d d_pos habit replyPrior) := hE

/-- Start the actual lower run chain with the same liveness condition as the
existing receipt-aware click producer; `clickKeptE` preserves it. -/
theorem activeLowerOk (hE : ∃ π, 0 < c.2.e.weight π) : ActiveLowerOk (K := setup P d d_pos habit replyPrior) R := by
  let W := clickKeptE P.lowerβ P.lowerρ P.lowerη P.lowerη_nonneg
  have good : ∀ (t : ℕ), t ≤ R.stock.halt.stop → W.Good (R.stock.lowerState t) := by
    intro t
    induction t with
    | zero => intro _; rw [R.stock.lowerState_zero]; exact hE
    | succ t ih =>
      intro ht
      have ht' : t ≤ R.stock.halt.stop := Nat.le_of_succ_le ht
      rw [R.stock.carried t ht']
      exact W.good_next (R.stock.run t ht').1 (ih ht')
  intro t ht
  exact W.ok_of_good (R.stock.run t ht).1 (good t ht)

private theorem clickEstimateSum {c₀ : SliceTables} {h₀ : HandedDown (Fin StateN)}
    (r : ClickRun c₀ P.lowerβ h₀) (hE : ∃ π, 0 < c₀.e.weight π) : ∑ s, r.estimate s = 1 := by
  exact c₀.softRunEstimate_sum P.lowerβ Nat.one_pos LifecycleCountSliceInstance.policyEquiv
    r.stopped (PointReceipts.vector (LifecycleCountSliceStart.startReceipts r.cell)) r.out (r.softLive hE) 0 (Nat.zero_le _)

theorem suppliedNormalizes (hOk : ActiveLowerOk (K := setup P d d_pos habit replyPrior) R) : SuppliedNormalizes (K := setup P d d_pos habit replyPrior) R := by
  intro t ht _
  exact clickEstimateSum (R.stock.run t ht).1 (hOk t ht)

/-- U1 is unchanged at the seed; on continuation raw B and both kinds' raw
counts remain positive by their respective count types. -/
theorem u1 (P : LifecycleUpperTransitions.Setup ι M Bn) : CountsPositive P.counts P.field :=
  countsPositive P.counts P.field

/-- U2 uses the identical indexed link, including the same leak. -/
theorem u2 (o : Fin (UpperObservationN ι)) : ∑ s, (setup P d d_pos habit replyPrior).link.toState o s = 1 :=
  (upperLink ι P.counts).sum_one o

/-- U3 applies unchanged to the linked marginal of the joint prediction,
using the original lifecycle alphabet before indexing the record. -/
theorem u3 (P : LifecycleUpperTransitions.Setup ι M Bn) :
    HandsDownClaimBelief (ι := ι) P.counts := handsDownClaimBelief P.counts

/-- The optional join applies U3's linked descent to the linked marginal.
Only the separate factor carries the outside coordinate. -/
theorem u3_linked_factor (Q : Joint (UpperObservationN ι) (ReplyN ι) → ℝ)
    (q : Fin StateN × Option (Fin (ReplyN ι)) → ℝ) (s : Fin StateN) (a : Option (Fin (ReplyN ι))) :
    (outsideJoinOptional (S₂ := Fin (UpperStateN ι)) (setup P d d_pos habit replyPrior).link).descend Q q (s, a) =
      (upperLink ι P.counts).descend (fun o => marginal (Sf := Outcomes (UpperObservationN ι) (ReplyN ι))
        Q true o) s * ∑ z, q (z, a) := rfl

abbrev LifecycleRecord (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Record ClickRecLevel (UpperObservationN ι) (ReplyN ι) (UpperPolicyN ι)
    (UpperStateN ι) (WholeN ι) (UpperActionN ι)

/-- Lifecycle U8: generic raw-record production with the linked click premises
supplied by the two initial habits and preservation along the actual run. -/
theorem u8 (hE : ∃ π, 0 < habit.weight π) (hLower : ∃ π, 0 < c.2.e.weight π) :
    ∃ rec : LifecycleRecord ι, rec.Valid ∧ rec.Records R ∧ rec.DeclaredRates declaredRates := by
  have ok := activeLowerOk R hLower
  obtain ⟨rec, hv, hr⟩ := producer R (whole ι) (upperPol ι) (hasHabit hE) ok (suppliedNormalizes R ok)
  have hρ := hr.2.2.2.2.2.2.2.2.1
  exact ⟨rec, hv, hr, hρ⟩

/-- U8 for consecutive actual runs, with the second run starting at `next`. -/
theorem u8_stack (hE : ∃ π, 0 < habit.weight π) (hLower : ∃ π, 0 < c.2.e.weight π)
    {c' : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι)) (Fin (UpperObservationN ι)) (Fin (ReplyN ι))}
    {h' : HandedDown (Fin (UpperStateN ι))} (R' : Run (setup P d d_pos habit replyPrior) c' h') (hc : c' = (setup P d d_pos habit replyPrior).level.next R) :
    ∃ rec rec' : LifecycleRecord ι, ValidStack [rec, rec'] ∧ rec.Records R ∧ rec'.Records R' ∧
      rec.DeclaredRates declaredRates ∧ rec'.DeclaredRates declaredRates := by
  have ok := activeLowerOk R hLower
  let W := clickKeptE P.lowerβ P.lowerρ P.lowerη P.lowerη_nonneg
  have hLower' : ∃ π, 0 < c'.2.e.weight π := by
    rw [hc, next_lower, R.stock.carried _ le_rfl]
    exact W.good_next _ (ok _ le_rfl)
  have ok' := activeLowerOk R' hLower'
  have he : HasHabit (K := setup P d d_pos habit replyPrior) := hasHabit hE
  exact ⟨assemble R (whole ι) (upperPol ι) he ok, assemble R' (whole ι) (upperPol ι) he ok',
    assemble_validStack R (whole ι) (upperPol ι) he ok (suppliedNormalizes R ok)
      R' ok' (suppliedNormalizes R' ok') hc,
    assemble_records R (whole ι) (upperPol ι) he ok,
    assemble_records R' (whole ι) (upperPol ι) he ok', rfl, rfl⟩

/-- The produced sidecar names the unique candidate identified by the actual
step-one click's enacted residual, not a separately chosen upper action. -/
theorem enacted_candidate (ht : 0 < R.stock.halt.stop) {rec : LifecycleRecord ι}
    (hr : rec.Records R) :
    ∃ E : Execution P (R.stock.run 1 ht).1 (R.stepOneRecord ht).val (R.stock.halt.turn 0 ht).action,
      ∀ i, P.field.residual i = E.record.facts.enactedAction.residual →
        rec.enacted = some (Fintype.equivFin ι i) := by
  obtain ⟨⟨E⟩, hi⟩ := (R.stepOneRecord ht).property.2
  refine ⟨E, fun i hir => ?_⟩
  rw [hr.1.2, action, dif_pos ht, (execution_tie P (R.stepOneRecord ht).property.1 E hi).2.2 i hir]

/-- BL-1E's statistic on the optional join's actual raw stream. -/
theorem stat_eq_oneStep : R.stat = oneStepPairMass
    (((setup P d d_pos habit replyPrior).upper c.1).trialFrom c.1.1 h)
    ((outsideJoinOptional (setup P d d_pos habit replyPrior).link).kernel (((setup P d d_pos habit replyPrior).upper c.1).trialFrom c.1.1 h).gen.model.A)
    (fun t => (outsideJoinOptional (S₂ := Fin (UpperStateN ι))
      (setup P d d_pos habit replyPrior).link).up (R.stock.passedTo t)) (action R.stock) :=
  R.stat_eq

/-- No reseeding: the second trial uses the normalized carried raw after row. -/
theorem next_trial_reads_after_counts {c' : State P.lower (Fin (UpperStateN ι)) (Fin (UpperActionN ι))
    (Fin (UpperObservationN ι)) (Fin (ReplyN ι))} (hc : c' = (setup P d d_pos habit replyPrior).level.next R)
    (h' : HandedDown (Fin (UpperStateN ι))) (u s s') :
    (((setup P d d_pos habit replyPrior).upper c'.1).trialFrom c'.1.1 h').gen.model.B u s s' =
      (afterB R).b u s s' / ∑ z, (afterB R).b u s z :=
  next_trial_reads_after R hc h' u s s'

/-- Reset exactly the second before-B to `bCount`, leaving the other tables
and the lower continuation alone. Strict forgetting at stop zero exposes
this reset even though normalizing a scaled row erases the difference. -/
noncomputable def reseed :=
  let next := (setup P d d_pos habit replyPrior).level.next R
  ((next.1.1, seedB P), next.2)

theorem plant_reseed_refused (hs : R.stock.halt.stop = 0) (hω : P.ρ.b.val < 1)
    (hseed : c.1.2.b = (seedB P).b) (u : Fin (UpperActionN ι)) (s s' : Fin (UpperStateN ι)) :
    ¬ RawB.CarriesB (afterB R) (reseed R).1.2 := by
  intro hcarry
  have hb := congrFun (congrFun (congrFun hcarry u) s) s'
  change (seedB P).b u s s' = ((setup P d d_pos habit replyPrior).level.next R).1.2.b u s s' at hb
  rw [next_b_stop_zero R hs, ← hseed] at hb
  exact (mul_lt_of_lt_one_left (c.1.2.pos u s s') hω).ne hb.symm

/-- Even if the reset state itself supplies a record, the previous record
cannot legally carry to it. -/
theorem plant_reseed_record_refused (hs : R.stock.halt.stop = 0) (hω : P.ρ.b.val < 1)
    (hseed : c.1.2.b = (seedB P).b) (u : Fin (UpperActionN ι)) (s s' : Fin (UpperStateN ι))
    {h' : HandedDown (Fin (UpperStateN ι))}
    (R' : Run (setup P d d_pos habit replyPrior) (reseed R) h') {rec rec' : LifecycleRecord ι}
    (hr : rec.Records R) (hr' : rec'.Records R') : ¬ rec.Carries rec' := by
  intro hc
  have hraw := hc.1
  rw [hr.2.2.2.2.2.2.1, hr'.2.2.2.2.2.1] at hraw
  exact plant_reseed_refused R hs hω hseed u s s' hraw

/-- Change just the outside likelihood forgetting rate to the linked rate. -/
noncomputable def sharedRate (rec : LifecycleRecord ι) : LifecycleRecord ι :=
  { rec with rhoAC := ⟨fun _ => linkedAForget, declaredRates.c⟩ }

theorem plant_wrong_rate_refused (rec : LifecycleRecord ι) :
    ¬ (sharedRate rec).DeclaredRates declaredRates := by
  intro hr
  have hh := congrArg (fun rates : KindForgetRates Bool => (rates.a false).val) hr
  change (9 / 10 : ℝ) = 1 at hh
  norm_num at hh

/-- Inspect the actual optional receipt in the lifecycle record. Absence
contributes zero to both the A summand and the C summand at that step. -/
theorem plant_none_no_count {rec : LifecycleRecord ι} (hr : rec.Records R)
    (t : Fin 2) (ht : t.val ≤ R.stock.halt.stop) (hn : (R.stock.run t.val ht).2 = none)
    (s : Fin (UpperStateN ι)) (o : Fin (ReplyN ι)) :
    rec.aTerm t false s o = 0 ∧ rec.vec t false o = 0 := by
  have ha : rec.outside t = none := (hr.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht).2.2.1.trans hn
  exact ⟨rec.absent_aTerm t ha s o, rec.absent_vec t ha o⟩

#print axioms runOfExecution
#print axioms execution_tie
#print axioms enacted_candidate
#print axioms activeLowerOk
#print axioms suppliedNormalizes
#print axioms u1
#print axioms u2
#print axioms u3
#print axioms u3_linked_factor
#print axioms u8
#print axioms u8_stack
#print axioms next_trial_reads_after_counts
#print axioms plant_reseed_refused
#print axioms plant_reseed_record_refused
#print axioms plant_wrong_rate_refused
#print axioms plant_none_no_count

end DarkTower.WarMachine.LifecycleUpperOutside
