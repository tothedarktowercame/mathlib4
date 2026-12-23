import DarkTower.WarMachine.LifecycleClickTransitions

/-!
# Enacted B at the one-kind lifecycle upper level

The stock upper record and stock A/C/D/E rules are unchanged. The sibling
level learns B from the full run, including enactment evidence for its one
possible upper transition. The next trial reads the carried raw counts.
-/

namespace DarkTower.WarMachine.LifecycleUpperTransitions

open scoped BigOperators
open DarkTower.AIF DarkTower.AIF.PolicyPrecision
open LifecycleTurn LifecycleClickModel LifecycleClickLevel LifecycleClickTransitions LifecycleUpper
open LifecycleCountSlice LifecycleCountSliceGeneral LifecycleCountSliceStart

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local instance : Nonempty (UpperState ι) := ⟨(Classical.choice ‹Nonempty ι›, fun _ => .holds)⟩
local instance : Nonempty (UpperObservation ι) := ⟨(Classical.choice ‹Nonempty ι›, .holds, false)⟩
local instance : NeZero (UpperStateN ι) := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩

abbrev UpperTables (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Concentrations (Fin (UpperStateN ι)) (Fin (UpperObservationN ι)) (Fin (UpperActionN ι)) 1

structure Setup (ι M Bn : Type) [Fintype ι] [DecidableEq ι] where
  counts : UpperCounts
  field : UpperField ι M Bn
  β : PolicyTemperature
  η : ℝ
  hη : 0 ≤ η
  ρ : ForgetRates
  score : (Fin (UpperStateN ι) → ℝ) → ℝ
  bound : ℝ
  lowerβ : PolicyTemperature
  lowerρ : ForgetRates
  lowerη : ℝ
  lowerη_nonneg : 0 ≤ lowerη

variable (K : Setup ι M Bn)

noncomputable abbrev Setup.lower : Level (Fin StateN) := clickLevelE K.lowerβ K.lowerρ K.lowerη K.lowerη_nonneg

noncomputable abbrev Setup.lowerRecorded : LevelRecorded K.lower ClickRecLevel :=
  clickRecordedE K.lowerβ K.lowerρ K.lowerη K.lowerη_nonneg

noncomputable abbrev Setup.link := upperLink ι K.counts

noncomputable abbrev Setup.stock : Level (Fin (UpperStateN ι)) :=
  K.lower.stackStopping (StoppingUpper.ofForgettingCounts (T₂ := 1) (U₂ := Fin (UpperActionN ι))
    K.link K.β Nat.one_pos K.η K.hη K.ρ) (fun p => K.score p ≤ K.bound)

abbrev State (ι : Type) [Fintype ι] [DecidableEq ι] := UpperTables ι × SliceTables

abbrev StockRun (c : State ι) (h : HandedDown (Fin (UpperStateN ι))) := K.stock.Run c h

variable {K} {c : State ι} {h : HandedDown (Fin (UpperStateN ι))}

/-- The upper move at 0 is followed by the *actual* lower click at step 1. -/
abbrev nextClick (R : StockRun K c h) (hs : 0 < R.halt.stop) := R.run 1 hs

noncomputable def chosen (R : StockRun K c h) (hs : 0 < R.halt.stop) : ι :=
  (Fintype.equivFin ι).symm (R.halt.turn 0 hs).action

private noncomputable abbrev clickTrial {c : SliceTables} {β : PolicyTemperature}
    {h : HandedDown (Fin StateN)} (_ : ClickRun c β h) := c.trialOf β Nat.one_pos (some h)

/-- Ground the candidate in the actual following click. The residual map
must identify a unique candidate for this form of evidence; a residual match
alone does not certify an index in a roster with aliases. -/
structure Execution (R : StockRun K c h) (hs : 0 < R.halt.stop) where
  record : ClickRecord
  stored : record.trialRecord = (nextClick R hs).record K.lowerρ K.lowerη K.lowerη_nonneg
  step : record.step = 1
  index : record.actionIndex = id
  boundary : BoundaryValid record.facts
  represents : ModelRecordRepresentsTrial (clickTrial (nextClick R hs)) (fun t p => stateEquiv (t, p))
    (fun v k => observationEquiv (v, k)) actionEquiv record
  worked : ClickWorksOnChosen K.field (chosen R hs) record.facts
  identifies : Function.Injective K.field.residual

/-- The concrete lower action was enacted, and the chosen upper index is
exactly the index of any candidate corresponding to that enacted residual. -/
theorem execution_tie (R : StockRun K c h) (hs : 0 < R.halt.stop) (E : Execution R hs) :
    (nextClick R hs).output.action = actionEquiv (selectedSliceAction E.record.facts.enactedAction) ∧
    E.record.facts.enactedAction.residual = K.field.residual (chosen R hs) ∧
    ∀ i, K.field.residual i = E.record.facts.enactedAction.residual →
      Fintype.equivFin ι i = (R.halt.turn 0 hs).action := by
  have he : E.record.facts.enactedAction.residual = K.field.residual (chosen R hs) :=
    (congrArg LifecycleAction.residual E.boundary.2.2.1.symm).trans E.worked
  refine ⟨output_action_eq_enacted (nextClick R hs) K.lowerρ K.lowerη K.lowerη_nonneg
    E.record E.stored E.step E.index E.boundary E.represents, he, ?_⟩
  intro i hi
  rw [E.identifies (hi.trans he)]
  exact (Fintype.equivFin ι).apply_symm_apply _

structure Run (K : Setup ι M Bn) (c : State ι) (h : HandedDown (Fin (UpperStateN ι))) where
  stock : StockRun K c h
  execution : ∀ hs : 0 < stock.halt.stop, Execution stock hs

/-- No action at stop 0; otherwise the certified action from the halted turn. -/
noncomputable def enacted (R : Run K c h) : Option (Fin (UpperActionN ι)) :=
  if hs : 0 < R.stock.halt.stop then some (R.stock.halt.turn 0 hs).action else none

local notation "X" => Concentrations.trialOf (Prod.fst c) K.β Nat.one_pos (some h)
local notation "J" => K.link.join (S₂ := Fin (UpperStateN ι))

noncomputable def mass (R : Run K c h) : Fin (UpperActionN ι) →
    Fin (UpperStateN ι) → Fin (UpperStateN ι) → ℝ :=
  oneStepPairMass X ((J).kernel (X).gen.model.A) (fun t => (J).up (R.stock.passedState t)) (enacted R)

theorem mass_off_action (R : Run K c h) (u : Fin (UpperActionN ι)) (hu : some u ≠ enacted R)
    (s' s : Fin (UpperStateN ι)) : mass R u s' s = 0 := by
  unfold mass
  cases he : enacted R with
  | none => rfl
  | some a =>
    change (if u = a then _ else 0) = 0
    exact if_neg (fun ha => hu (congrArg some ha |>.trans he.symm))

theorem mass_nonneg (R : Run K c h) (u s' s) : 0 ≤ mass R u s' s := by
  unfold mass
  cases enacted R with
  | none => exact le_rfl
  | some a =>
    change 0 ≤ if u = a then _ else 0
    split_ifs
    · exact mul_nonneg ((X).softSmoothedMassUpTo_nonneg _
        ((J).kernel_nonneg _ (X).gen.model.A_nonneg) _ _ _ _ _)
        ((X).softSmoothedMassUpTo_nonneg _ ((J).kernel_nonneg _ (X).gen.model.A_nonneg) _ _ _ _ _)
    · exact le_rfl

noncomputable def afterE (R : Run K c h) : UpperTables ι :=
  { (K.stock.next R.stock).1 with
    b := fun u s s' => K.ρ.b.val * c.1.b u s s' + K.η * mass R u s' s
    b_pos := fun u s s' => add_pos_of_pos_of_nonneg (mul_pos K.ρ.b.pos (c.1.b_pos u s s'))
      (mul_nonneg K.hη (mass_nonneg R u s' s)) }

noncomputable def levelE (K : Setup ι M Bn) : Level (Fin (UpperStateN ι)) where
  State := K.stock.State
  prior := K.stock.prior
  Run := Run K
  estimate := fun R => K.stock.estimate R.stock
  estimate_nonneg := fun R => K.stock.estimate_nonneg R.stock
  steps := fun R => K.stock.steps R.stock
  totalSteps := fun R => K.stock.totalSteps R.stock
  next := fun R => (afterE R, (K.stock.next R.stock).2)

theorem enacted_eq_some (R : Run K c h) (hs : 0 < R.stock.halt.stop) :
    enacted R = some (R.stock.halt.turn 0 hs).action := dif_pos hs

theorem enacted_eq_none (R : Run K c h) (hs : R.stock.halt.stop = 0) : enacted R = none := by
  simp [enacted, hs]

theorem afterE_stop_zero (R : Run K c h) (hs : R.stock.halt.stop = 0) (u s s') :
    (afterE R).b u s s' = K.ρ.b.val * c.1.b u s s' := by
  change _ + K.η * mass R u s' s = _
  rw [mass_off_action R u (by rw [enacted_eq_none R hs]; exact Option.some_ne_none _) s' s,
    mul_zero, add_zero]

/-- At the one-step stop, the whole supported slice has unit mass. -/
theorem mass_enacted_sum (R : Run K c h) (hs : 0 < R.stock.halt.stop) :
    ∑ s', ∑ s, mass R (R.stock.halt.turn 0 hs).action s' s = 1 := by
  let a := (R.stock.halt.turn 0 hs).action
  let p : Policy (Fin (UpperActionN ι)) 1 := fun _ => a
  let kernel := (J).kernel (X).gen.model.A
  let stream := fun t => (J).up (R.stock.passedState t)
  have hK : ∀ s ω, 0 ≤ kernel s ω := (J).kernel_nonneg _ (X).gen.model.A_nonneg
  have hpos : ∀ s ω, 0 < kernel s ω := K.link.kernel_pos (upperLink_hL K.counts) _
    (c.1.trial_A_pos K.β Nat.one_pos)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
    ((X).softBeliefUnder_isSome_of_pos kernel hK stream hpos p 1)
  have h₀ := (X).sum_softSmoothedMassUpTo_of_some kernel hK stream 1 p 0 (by decide) hb
  have h₁ := (X).sum_softSmoothedMassUpTo_of_some kernel hK stream 1 p 1 le_rfl hb
  unfold mass
  rw [enacted_eq_some R hs]
  change ∑ s', ∑ s, (if a = a then (X).softSmoothedMassUpTo kernel stream 1 p 1 s' *
    (X).softSmoothedMassUpTo kernel stream 1 p 0 s else 0) = 1
  simp only [if_true, ← Finset.mul_sum, h₀, mul_one, h₁]

/-- The field is absent at a zero-step upper stop. State indices of the
sidecar are in `u s' s` order, unlike the raw counts `u s s'`. -/
structure Sidecar (ι : Type) [Fintype ι] [DecidableEq ι] where
  enacted : Option (Fin (UpperActionN ι))
  table : LearnedTransitions (UpperStateN ι) (UpperActionN ι)

noncomputable def sidecar (R : Run K c h) : Sidecar ι where
  enacted := enacted R
  table := {
    before := fun u s' s => c.1.b u s s'
    after := fun u s' s => (afterE R).b u s s'
    omega := K.ρ.b.val
    eta := K.η
    pairMass := mass R }

/-- Tie all stored numbers to the executed run, not to producer assertions. -/
def Sidecar.ValidFor (B : Sidecar ι) (R : Run K c h) : Prop :=
  B.table.Valid ∧ B.enacted = LifecycleUpperTransitions.enacted R ∧ B.table.pairMass = mass R ∧
    B.table.before = (fun u s' s => c.1.b u s s') ∧
    B.table.after = (fun u s' s => (afterE R).b u s s') ∧
    B.table.omega = K.ρ.b.val ∧ B.table.eta = K.η

theorem sidecar_valid (R : Run K c h) : (sidecar R).ValidFor R :=
  ⟨⟨K.ρ.b.pos, K.ρ.b.le_one, K.hη, fun u s' s => c.1.b_pos u s s', fun _ _ _ => rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The upper sidecar ties the action to the unique candidate grounded by the
actual next lower click, wherever an upper move was made. -/
theorem sidecar_enacted_candidate (R : Run K c h) (hs : 0 < R.stock.halt.stop)
    {B : Sidecar ι} (hB : B.ValidFor R) {i : ι}
    (hi : K.field.residual i = (R.execution hs).record.facts.enactedAction.residual) :
    B.enacted = some (Fintype.equivFin ι i) := by
  rw [hB.2.1, enacted_eq_some R hs, (execution_tie R.stock hs (R.execution hs)).2.2 i hi]

/-- Require equality of raw counts, not just normalized transition rows. -/
def CarriesB (B B' : Sidecar ι) : Prop := B'.table.before = B.table.after

/-- The same raw comparison against a next trial's count state, before a
next run (and hence its own sidecar) even exists. -/
def CarriesBTo (B : Sidecar ι) (next : UpperTables ι) : Prop :=
  (fun u s' s => next.b u s s') = B.table.after

theorem carriesB_iff_carriesBTo (R' : Run K c h) {B B' : Sidecar ι} (hB' : B'.ValidFor R') :
    CarriesB B B' ↔ CarriesBTo B c.1 := by
  rw [CarriesB, CarriesBTo, hB'.2.2.2.1]

theorem carriesB_of_next (R : Run K c h) {c' : State ι} {h' : HandedDown (Fin (UpperStateN ι))}
    (R' : Run K c' h') {B B' : Sidecar ι} (hB : B.ValidFor R) (hB' : B'.ValidFor R')
    (hc : c' = (levelE K).next R) : CarriesB B B' := by
  rw [CarriesB, hB'.2.2.2.1, hB.2.2.2.2.1, hc]
  rfl

/-- The dependent type of the next stock run uses this very trial; no seed is
reconstructed. Its B is the previous sidecar's after-counts normalized. -/
theorem next_trial_reads_after (R : Run K c h) {B : Sidecar ι} (hB : B.ValidFor R)
    {c' : State ι} (hc : c' = (levelE K).next R) (h' : HandedDown (Fin (UpperStateN ι)))
    (u s s') : ((c'.1).trialOf K.β Nat.one_pos (some h')).gen.model.B u s s' =
      B.table.after u s' s / ∑ z, B.table.after u z s := by
  subst c'
  rw [hB.2.2.2.2.1]
  rfl

abbrev StockRecord (ι : Type) [Fintype ι] [DecidableEq ι] :=
  StackRecord ClickRecLevel (UpperPolicyN ι) (UpperStateN ι) (UpperObservationN ι) (UpperActionN ι) 1

abbrev stackRecords (R : Run K c h) (S : StockRecord ι) : Prop :=
  c.1.StackRecords K.lowerRecorded (upperPol ι) K.link K.β Nat.one_pos K.η K.hη K.ρ K.score
    K.bound h R.stock S

abbrev stackOk (R : Run K c h) : Prop :=
  c.1.StackOk K.lowerRecorded (upperPol ι) K.link K.β Nat.one_pos K.score K.bound h R.stock

/-- Reuse the stock through-stop identity, projecting only A/C/D/E. -/
theorem afterE_other_counts (R : Run K c h) :
    let a := afterE R
    let b := c.1.softRunAfter K.β Nat.one_pos (hd := some h) R.stock.halt (fun t => K.link.ascend (R.stock.passedTo t))
      (fun t o => K.link.ascend_nonneg _ (R.stock.passedTo_nonneg t) o) K.ρ K.η K.hη
    a.a = b.a ∧ a.c = b.c ∧ a.d = b.d ∧ a.e = b.e := by
  have he := Concentrations.stack_learn_eq_after (η := K.η) (hη := K.hη) (ρ := K.ρ)
    (L := K.link) (β := K.β) (hT := Nat.one_pos) (R := R.stock)
  have ha := congrArg Concentrations.a he
  have hc := congrArg Concentrations.c he
  have hd := congrArg Concentrations.d he
  have hh := congrArg Concentrations.e he
  exact ⟨ha, hc, hd, hh⟩

/-- Stock carry on A/C/D/E, settings, link and the adjacent lower records.
Unlike `StackRecords.carries`, no equality of the old and new B is required. -/
theorem stock_carries (R : Run K c h) {c' : State ι} {h' : HandedDown (Fin (UpperStateN ι))}
    (R' : Run K c' h') {S S' : StockRecord ι} (hs : stackRecords R S) (hs' : stackRecords R' S')
    (hc : c' = (levelE K).next R) : S.Carries S' := by
  have hupper : c'.1 = afterE R := congrArg Prod.fst hc
  have hlower : c'.2 = R.stock.lowerState (R.stock.halt.stop + 1) := congrArg Prod.snd hc
  obtain ⟨ha, hc', hd, he⟩ := afterE_other_counts R
  have hs₀ := hs
  have hs₀' := hs'
  obtain ⟨out, _, hup, hlink, _⟩ := hs₀
  obtain ⟨out', _, hup', hlink', _⟩ := hs₀'
  refine ⟨?_, hlink'.trans hlink.symm, fun Lr Lr' hl hl' => ?_⟩
  · rw [hup, hup']
    refine ⟨⟨_, _, rfl, rfl, ?_, ?_⟩, ⟨?_, ?_⟩,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    · exact congrArg (fun a => fun s o => a.conc o s) ((congrArg Concentrations.a hupper).trans ha)
    · exact (congrArg Concentrations.c hupper).trans hc'
    · exact (congrArg Concentrations.d hupper).trans hd
    · exact congrArg (fun e => fun p => e.weight (upperPol ι p))
        ((congrArg Concentrations.e hupper).trans he)
  · have hstop : S.upper.stop = ⟨R.stock.halt.stop, Nat.lt_succ_of_le R.stock.halt.stop_le⟩ := by
      rw [hup]
      rfl
    rw [hstop] at hl
    obtain ⟨ht, hr⟩ := hs.lower_records hl
    obtain ⟨ht', hr'⟩ := hs'.lower_records hl'
    exact K.lowerRecorded.carries _ _ Lr Lr'
      (R'.stock.lowerState_zero.trans (hlower.trans (R.stock.carried R.stock.halt.stop le_rfl))) hr hr'

/-- The stock part of the new level's record is produced and checked by the
unchanged stack record relation. B is certified by the accompanying sidecar. -/
noncomputable def recordedE (K : Setup ι M Bn) :
    LevelRecorded (levelE K) (ClickRecLevel.stack (UpperPolicyN ι) (UpperStateN ι)
      (UpperObservationN ι) (UpperActionN ι) 1) where
  Ok := fun R => stackOk R
  Records := fun R S => stackRecords R S
  exists_records := fun _ hOk => Concentrations.stackRecords_exists hOk
  valid := fun _ _ hS hOk => Concentrations.StackRecords.valid hS hOk
  handed := fun _ _ hS => Concentrations.StackRecords.handed hS
  passed := fun _ _ hS => Concentrations.StackRecords.passed hS
  prior_counts := fun R S hS s => by
    obtain ⟨out, _, hup, _⟩ := hS
    change _ = S.upper.dBefore s / ∑ s', S.upper.dBefore s'
    rw [hup]
    rfl
  carries := fun R R' _ _ hc hS hS' => stock_carries R R' hS hS' hc


/-- The same active turn is visible in the stock step record. -/
theorem stock_action (R : Run K c h) {S : StockRecord ι} (hS : stackRecords R S)
    (hs : 0 < R.stock.halt.stop) :
    ((S.upper.step 0).bind StepRecord.action) = enacted R := by
  obtain ⟨out, hout, hup, _⟩ := hS
  rw [hup, enacted_eq_some R hs]
  have hout0 : out 0 = R.stock.halt.turn 0 hs := hout 0 hs
  simp only [Concentrations.upperRecord, Concentrations.softRunRecord, Fin.val_zero,
    Nat.zero_le, dite_true, if_true, Option.bind_some, Concentrations.softRunStep, hs]
  change some (out 0).action = _
  rw [hout0]

/-- The ordinary record and the enacted-B sidecar record the same admissible
run. The stock relation does not assert B carry on its own. -/
theorem records_with_sidecar (R : Run K c h) (hOk : stackOk R) :
    ∃ S : StockRecord ι, stackRecords R S ∧ S.Valid 0 ∧ (sidecar R).ValidFor R := by
  obtain ⟨S, hS⟩ := Concentrations.stackRecords_exists hOk
  exact ⟨S, hS, Concentrations.StackRecords.valid hS hOk, sidecar_valid R⟩

theorem records_carry_with_sidecars (R : Run K c h) {c' : State ι}
    {h' : HandedDown (Fin (UpperStateN ι))} (R' : Run K c' h')
    {S S' : StockRecord ι} (hs : stackRecords R S) (hs' : stackRecords R' S')
    {B B' : Sidecar ι} (hB : B.ValidFor R) (hB' : B'.ValidFor R')
    (hc : c' = (levelE K).next R) : S.Carries S' ∧ CarriesB B B' :=
  ⟨stock_carries R R' hs hs' hc, carriesB_of_next R R' hB hB' hc⟩

section Plants

private noncomputable def reform (B : Sidecar ι) (a : Option (Fin (UpperActionN ι)))
    (m : Fin (UpperActionN ι) → Fin (UpperStateN ι) → Fin (UpperStateN ι) → ℝ) : Sidecar ι :=
  { enacted := a
    table := { B.table with
      pairMass := m
      after := fun u s' s => B.table.omega * B.table.before u s' s + B.table.eta * m u s' s } }

omit [Nonempty ι] in
private theorem reform_valid (B : Sidecar ι) {a m} (hv : B.table.Valid) :
    (reform B a m).table.Valid := ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, fun _ _ _ => rfl⟩

/-- (i) The producer adds a unit at an unenacted cell and repairs the after
arithmetic. The actual statistic remains zero there. -/
theorem plant_unenacted_credit (R : Run K c h) (u s' s) (hu : some u ≠ enacted R) :
    let B := reform (sidecar R) (enacted R) (fun v t' t =>
      if (v, t', t) = (u, s', s) then 1 else mass R v t' t)
    B.table.Valid ∧ ¬ B.ValidFor R := by
  dsimp only
  refine ⟨reform_valid _ (sidecar_valid R).1, ?_⟩
  intro hb
  have hp := congrFun (congrFun (congrFun hb.2.2.1 u) s') s
  change (if (u, s', s) = (u, s', s) then 1 else _) = mass R u s' s at hp
  rw [if_pos rfl, mass_off_action R u hu] at hp
  norm_num at hp

/-- (ii) Substitute another index from the finite roster, moving the whole
slice and recomputing after. This survives both arithmetic and support checks
relative to the forged field, but cannot certify the action of this run. -/
theorem plant_wrong_action (R : Run K c h) (hs : 0 < R.stock.halt.stop)
    (u : Fin (UpperActionN ι)) (hu : u ≠ (R.stock.halt.turn 0 hs).action) :
    let B := reform (sidecar R) (some u) (fun v s' s =>
      if v = u then mass R (R.stock.halt.turn 0 hs).action s' s else 0)
    B.table.Valid ∧ (∀ v s' s, some v ≠ B.enacted → B.table.pairMass v s' s = 0) ∧
      ¬ B.ValidFor R := by
  dsimp only
  refine ⟨reform_valid _ (sidecar_valid R).1,
    fun v s' s hv => if_neg (fun h => hv (congrArg some h)), ?_⟩
  intro hb
  exact hu (Option.some.inj (hb.2.1.trans (enacted_eq_some R hs)))

/-- The wrong-action mutation really moves the unit of transition mass. -/
theorem plant_wrong_action_moves_mass (R : Run K c h) (hs : 0 < R.stock.halt.stop)
    (u : Fin (UpperActionN ι)) (hu : u ≠ (R.stock.halt.turn 0 hs).action) :
    let B := reform (sidecar R) (some u) (fun v s' s =>
      if v = u then mass R (R.stock.halt.turn 0 hs).action s' s else 0)
    (∑ s', ∑ s, B.table.pairMass u s' s) = 1 ∧ (∑ s', ∑ s, mass R u s' s) = 0 := by
  have hne : some u ≠ enacted R := by
    rw [enacted_eq_some R hs]
    exact fun he => hu (Option.some.inj he)
  constructor
  · change (∑ s', ∑ s, if u = u then mass R (R.stock.halt.turn 0 hs).action s' s else 0) = 1
    simp only [if_true, mass_enacted_sum R hs]
  · simp [mass_off_action R u hne]

/-- (iii) Change one after cell while preserving before, action, pair mass
and rates (in particular this holds at η=1/2, ω_B=3/4). -/
theorem plant_after_count (R : Run K c h) (u s' s) :
    let T := (sidecar R).table
    let B : Sidecar ι := { sidecar R with
      table := { T with
        after := fun v t' t => if (v, t', t) = (u, s', s) then T.after v t' t + 1 else T.after v t' t } }
    ¬ B.ValidFor R := by
  dsimp only
  intro hb
  have ha := congrFun (congrFun (congrFun hb.2.2.2.2.1 u) s') s
  change (if (u, s', s) = (u, s', s) then (afterE R).b u s s' + 1 else _) = _ at ha
  rw [if_pos rfl] at ha
  linarith

/-- The re-seeding plant resets only B to `upperTables`, preserving the
otherwise carried A/C/D/E and the carried lower state. -/
noncomputable def reseed (R : Run K c h) [DecidableEq M] : State ι :=
  let a := afterE R
  let seed := upperTables K.counts K.field a.d a.d_pos a.e
  ({ a with b := seed.b, b_pos := seed.b_pos }, (levelE K).next R |>.2)

/-- Check the constructed positive, re-seeded trial directly, with no assumed
second run: its before-counts differ after non-unit forgetting at stop 0. -/
theorem reseed_counts_refused [DecidableEq M] (R : Run K c h) (hs : R.stock.halt.stop = 0)
    (hω : K.ρ.b.val < 1) (hseed : (reseed R).1.b = c.1.b)
    (u : Fin (UpperActionN ι)) (s s' : Fin (UpperStateN ι)) :
    ¬ CarriesBTo (sidecar R) (reseed R).1 := by
  intro hcarry
  have hb := congrFun (congrFun (congrFun hcarry u) s') s
  change (reseed R).1.b u s s' = (afterE R).b u s s' at hb
  rw [hseed, afterE_stop_zero R hs] at hb
  exact (mul_lt_of_lt_one_left (c.1.b_pos u s s') hω).ne hb.symm

/-- (iv.a) On a run starting from seed B with a zero-step stop and non-unit
forgetting, re-seeding changes the next before-count. Even a valid sidecar of
an actual run at the reset state is refused as a continuation. -/
theorem plant_reseed_refused [DecidableEq M] (R : Run K c h) (hs : R.stock.halt.stop = 0)
    (hω : K.ρ.b.val < 1) (hseed : (reseed R).1.b = c.1.b)
    {h' : HandedDown (Fin (UpperStateN ι))} (R' : Run K (reseed R) h')
    (u : Fin (UpperActionN ι)) (s s' : Fin (UpperStateN ι)) :
    (sidecar R').ValidFor R' ∧ ¬ CarriesB (sidecar R) (sidecar R') := by
  exact ⟨sidecar_valid R', fun hc => reseed_counts_refused R hs hω hseed u s s'
    ((carriesB_iff_carriesBTo R' (sidecar_valid R')).mp hc)⟩

/-- Double a single whole row of the candidate next table. -/
noncomputable def scaleRow (a : UpperTables ι) (u₀ : Fin (UpperActionN ι))
    (s₀ : Fin (UpperStateN ι)) : UpperTables ι :=
  { a with
    b := fun u s s' => if u = u₀ ∧ s = s₀ then 2 * a.b u s s' else a.b u s s'
    b_pos := fun u s s' => by
      split_ifs
      · exact mul_pos (by norm_num) (a.b_pos u s s')
      · exact a.b_pos u s s' }

/-- The normalized B of the altered trial is unchanged, including the
altered row. Raw counts therefore cannot be checked by normalized B alone. -/
theorem scaleRow_trial_B (a : UpperTables ι) (u₀ : Fin (UpperActionN ι))
    (s₀ : Fin (UpperStateN ι)) (β : PolicyTemperature) (h : HandedDown (Fin (UpperStateN ι))) :
    ((scaleRow a u₀ s₀).trialOf β Nat.one_pos (some h)).gen.model.B =
      (a.trialOf β Nat.one_pos (some h)).gen.model.B := by
  funext u s s'
  change (scaleRow a u₀ s₀).b u s s' / (∑ z, (scaleRow a u₀ s₀).b u s z) =
    a.b u s s' / (∑ z, a.b u s z)
  unfold scaleRow
  by_cases hrow : u = u₀ ∧ s = s₀
  · simp only [if_pos hrow, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
  · simp only [if_neg hrow]

theorem scale_row_counts_refused (R : Run K c h) (u : Fin (UpperActionN ι))
    (s s' : Fin (UpperStateN ι)) : ¬ CarriesBTo (sidecar R) (scaleRow (afterE R) u s) := by
  intro hcarry
  have hb := congrFun (congrFun (congrFun hcarry u) s') s
  change (scaleRow (afterE R) u s).b u s s' = (afterE R).b u s s' at hb
  have hpos := (afterE R).b_pos u s s'
  simp [scaleRow] at hb
  linarith

/-- (iv.b) The row-scaled trial can have a valid sidecar of its own, but the
raw before-counts do not carry, even though all normalized B cells match. -/
theorem plant_scale_row_refused (R : Run K c h) (u : Fin (UpperActionN ι))
    (s s' : Fin (UpperStateN ι)) {h' : HandedDown (Fin (UpperStateN ι))}
    (R' : Run K (scaleRow (afterE R) u s, (levelE K).next R |>.2) h') :
    (sidecar R').ValidFor R' ∧ ¬ CarriesB (sidecar R) (sidecar R') := by
  exact ⟨sidecar_valid R', fun hc => scale_row_counts_refused R u s s'
    ((carriesB_iff_carriesBTo R' (sidecar_valid R')).mp hc)⟩

end Plants

#print axioms execution_tie
#print axioms sidecar_valid
#print axioms sidecar_enacted_candidate
#print axioms carriesB_of_next
#print axioms next_trial_reads_after
#print axioms stock_carries


end DarkTower.WarMachine.LifecycleUpperTransitions
