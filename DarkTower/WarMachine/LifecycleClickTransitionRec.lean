import DarkTower.WarMachine.LifecycleClickRecordTol
import DarkTower.WarMachine.LifecycleTransitionCheck

/-! # Lower B-learning on the supplied click record

Only the enacted pair can use a tolerance, and only when the recorded inputs
have no exact rational representation. Raw counts are not recovered from B.
Nothing here encloses an ideal run. -/

namespace DarkTower.WarMachine.LifecycleClickTransitionRec

open DarkTower.AIF DarkTower.AIF.PolicyPrecision OutsideKindRecord
open LifecycleTurn LifecycleTurnModel LifecycleClickModel LifecycleClickLevel LifecycleCountSlice
open LifecycleCountSliceGeneral LifecycleCountSliceStart LifecycleUpper
open LifecycleClickRecordTol LifecycleClickModelD LifecycleTransitionCheck
open LifecycleCountSliceInstance (PolicyN)

set_option autoImplicit false

abbrev ClickPayload := TrialRecord PolicyN StateN ObservationN ActionN 1

/-- An explicit `.nothing` contributes the unit likelihood. A missing step
or missing receipt is different: there is no input to check. -/
noncomputable def effectiveAt (R : ClickPayload) (t : Fin 2) : Option (Fin StateN → ℝ) := do
  let r ← R.step t
  let rc ← R.rcv t
  match rc with
  | .nothing => some (fun _ => 1)
  | _ => r.likOf rc

/-- Read the independently recorded action and all four pair inputs. -/
noncomputable def readPair (R : ClickPayload) : Option (Fin ActionN × PairInputs StateN ActionN ℝ) := do
  let r ← R.step 0
  let a ← r.action
  let l₀ ← effectiveAt R 0
  let l₁ ← effectiveAt R 1
  pure (a, ⟨r.D, r.B, l₀, l₁⟩)

theorem readPair_step {R : ClickPayload} {a : Fin ActionN} {I : PairInputs StateN ActionN ℝ}
    (h : readPair R = some (a, I)) :
    ∃ r, R.step 0 = some r ∧ r.action = some a ∧ r.B = I.B := by
  unfold readPair at h
  cases hr : R.step 0 with
  | none => simp [hr] at h
  | some r =>
    cases ha : r.action with
    | none => simp [hr, ha] at h
    | some u =>
      cases h₀ : effectiveAt R 0 with
      | none => simp [hr, h₀] at h
      | some l₀ =>
        cases h₁ : effectiveAt R 1 with
        | none => simp [hr, h₀, h₁] at h
        | some l₁ =>
          simp [hr, h₀, h₁] at h
          simp [ha] at h
          exact ⟨r, rfl, ha.trans (congrArg some h.1), congrArg PairInputs.B h.2⟩

/-- The checker stores B in successor/source order. R1 stores source first. -/
def pairInputs {nS nU : ℕ} (I : Inputs nS nU) : PairInputs nS nU ℚ :=
  ⟨I.prior, fun u s s' => I.stepB u s' s, I.likelihood 0, I.likelihood 1⟩

theorem pair_eq {nS nU : ℕ} (I : Inputs nS nU) {a : Fin nU}
    (ha : I.action = some a) (s' s : Fin nS) : I.pair a s' s = (pairInputs I).pair a s' s := by
  simp [Inputs.pair, ha, Inputs.forward₀, Inputs.forward₁, Inputs.backward₀, Inputs.evidence,
    pairInputs, PairInputs.pair, PairInputs.forward₀, PairInputs.forward₁]

/-- Shared BL-3E adapter for an enacted row, available to the outside record
attachment as well. The rational checker cannot certify the fallback branch. -/
theorem checkB_pair_exact {nS nU : ℕ} (I : Inputs nS nU) (Q : BRecord nS nU)
    {a : Fin nU} (ha : I.action = some a) (hc : checkB I Q = true) (ε : ℝ) :
    (pairInputs I).toReal.Checks ε a (Q.toReal.pairMass a) := by
  obtain ⟨_, _, _, _, _, _, _, cells⟩ : Checks I Q := of_decide_eq_true hc
  refine Or.inl ⟨pairInputs I, rfl, fun s' s => ?_⟩
  exact congrArg (fun q : ℚ => (q : ℝ)) ((cells a s' s).2.2.2.1.trans (pair_eq I ha s' s))

theorem checkB_off_action {nS nU : ℕ} (I : Inputs nS nU) (Q : BRecord nS nU)
    (hc : checkB I Q = true) {u : Fin nU} (hu : some u ≠ I.action) (s' s : Fin nS) :
    Q.toReal.pairMass u s' s = 0 := by
  obtain ⟨_, _, _, _, _, _, _, cells⟩ : Checks I Q := of_decide_eq_true hc
  change (Q.pairMass u s' s : ℝ) = 0
  rw [(cells u s' s).2.2.2.1]
  cases ha : I.action with
  | none => simp [Inputs.pair, ha]
  | some a =>
    have hne : u ≠ a := fun e => hu (ha ▸ congrArg some e)
    simp [Inputs.pair, ha, hne]

/-- Raw starting counts and rates supplied independently of the normalized
rows. Entries in `before` have the learner payload's successor/source order. -/
structure RawSettings where
  before : Fin ActionN → Fin StateN → Fin StateN → ℝ
  omega : ℝ
  eta : ℝ

/-- The separate lower attachment carries both raw tables and the actual B
learning settings (none of these are fields of `TrialRecord`). -/
structure TransitionSidecarRec where
  enacted : Fin ActionN
  table : LearnedTransitions StateN ActionN

/-- `table.Valid` supplies strict raw-before positivity. This is `RawB.norm`
in source/successor order; the sidecar arrays themselves are transposed. -/
noncomputable def TransitionSidecarRec.beforeNorm (S : TransitionSidecarRec)
    (u : Fin ActionN) (s s' : Fin StateN) : ℝ :=
  S.table.before u s' s / ∑ z, S.table.before u z s

structure TransitionSidecarRec.Attached (S : TransitionSidecarRec) (A : RawSettings) : Prop where
  before : S.table.before = A.before
  omega : S.table.omega = A.omega
  eta : S.table.eta = A.eta

structure TransitionSidecarRec.ValidFor (S : TransitionSidecarRec)
    {trial : ClickTrial} {ε : ℝ} (T : TypedClickRec trial ε) (A : RawSettings) : Prop where
  attached : S.Attached A
  numeric : S.table.Valid
  certified : T.boxes.Certified (some S.enacted)
  row : ∀ t r, T.record.trialRecord.step t = some r → r.B = S.beforeNorm
  off : ∀ u, u ≠ S.enacted → ∀ s' s, S.table.pairMass u s' s = 0
  pair : ∃ I, readPair T.record.trialRecord = some (S.enacted, I) ∧
    I.Checks ε S.enacted (S.table.pairMass S.enacted)

/-- The exact normalized rows come from a positive raw table, obtained by
transposing the supplied counts, not by inverting the recorded probabilities. -/
def TransitionSidecarRec.rawBefore (S : TransitionSidecarRec) (h : S.table.Valid) :
    OutsideKindEnactedB.RawB (Fin StateN) (Fin ActionN) :=
  ⟨fun u s s' => S.table.before u s' s, fun u s s' => h.2.2.2.1 u s' s⟩

theorem TransitionSidecarRec.ValidFor.raw_norm {trial : ClickTrial} {ε : ℝ}
    {T : TypedClickRec trial ε} {A : RawSettings} {S : TransitionSidecarRec} (h : S.ValidFor T A)
    {t : Fin 2} {r : StepRecord PolicyN StateN ObservationN ActionN 1}
    (hr : T.record.trialRecord.step t = some r) : r.B = (S.rawBefore h.numeric).norm := h.row t r hr

/-- A supplied sidecar certifies the same learned B used by the D-aware
adapter, in the record's source/successor order. -/
theorem TransitionSidecarRec.ValidFor.modelB_raw_norm {trial : ClickTrial} {ε : ℝ}
    {T : TypedClickRec trial ε} {A : RawSettings} {S : TransitionSidecarRec} (h : S.ValidFor T A)
    {r : StepRecord PolicyN StateN ObservationN ActionN 1} (hr : T.record.trialRecord.step 0 = some r)
    (u : SliceAction) (s s' : SliceState) :
    T.model.B u s s' = (S.rawBefore h.numeric).norm (actionEquiv u)
      (T.record.stateIndex (stateEquiv s)) (T.record.stateIndex (stateEquiv s')) := by
  rw [T.stepZero_modelB hr, h.raw_norm hr]

theorem TransitionSidecarRec.ValidFor.enacted_recorded {trial : ClickTrial} {ε : ℝ}
    {T : TypedClickRec trial ε} {A : RawSettings} {S : TransitionSidecarRec} (h : S.ValidFor T A) :
    (T.record.trialRecord.step 0).bind StepRecord.action = some S.enacted := by
  obtain ⟨_, hread, _⟩ := h.pair
  obtain ⟨_, hr, ha, _⟩ := readPair_step hread
  rw [hr]
  exact ha

def TransitionSidecarRec.CarriesB (S S' : TransitionSidecarRec) : Prop :=
  S'.table.before = S.table.after

/-- Checking two supplied attachments checks raw continuity, not just that
the normalized matrices agree. Neither click is produced by this predicate. -/
def ValidConsecutiveB {trial trial' : ClickTrial} {ε : ℝ}
    (T : TypedClickRec trial ε) (T' : TypedClickRec trial' ε) (A A' : RawSettings)
    (S S' : TransitionSidecarRec) : Prop :=
  S.ValidFor T A ∧ S'.ValidFor T' A' ∧ S.CarriesB S'

theorem checkCarryB_sound_rec (Q Q' : BRecord StateN ActionN) (a a' : Fin ActionN)
    (hc : checkCarryB Q Q' = true) :
    (⟨a, Q.toReal⟩ : TransitionSidecarRec).CarriesB ⟨a', Q'.toReal⟩ := checkCarryB_sound Q Q' hc

private theorem certified_of_read {trial : ClickTrial} {ε : ℝ} (T : TypedClickRec trial ε)
    {a : Fin ActionN} {I : PairInputs StateN ActionN ℝ}
    (h : readPair T.record.trialRecord = some (a, I)) : T.boxes.Certified (some a) := by
  obtain ⟨r, hr, ha, _⟩ := readPair_step h
  obtain ⟨r', u, hr', hu, _, hc⟩ := T.certified.1
  have e := Option.some.inj (hr.symm.trans hr')
  subst r'
  rw [Option.some.inj (hu.symm.trans ha)] at hc
  exact hc

/-- The executable checker authenticates the sidecar against exact rational
casts of the *record's* pair inputs. The fallback branch is not certified
by the rational checker. The action is independently obtained from the
record, and the checker also preserves its enactment provenance. -/
theorem checkB_click_sound_rec {trial : ClickTrial} {ε : ℝ} (T : TypedClickRec trial ε)
    (A : RawSettings) (I : Inputs StateN ActionN) (Q : BRecord StateN ActionN) (a : Fin ActionN)
    (hread : readPair T.record.trialRecord = some (a, (pairInputs I).toReal))
    (he : I.enactment = some ⟨a, T.record.facts.enactmentEvidence⟩)
    (hA : Q.RepresentsSettings A.before A.omega A.eta) (hc : checkB I Q = true) :
    Q.enactment = I.enactment ∧ (⟨a, Q.toReal⟩ : TransitionSidecarRec).ValidFor T A := by
  have ha : I.action = some a := by simp [Inputs.action, he]
  have hv : Checks I Q := of_decide_eq_true hc
  refine ⟨hv.1, ⟨⟨hA.before_eq, hA.omega_eq, hA.eta_eq⟩, checkB_numeric_sound I Q hc,
    certified_of_read T hread, ?_, ?_, ⟨_, hread, checkB_pair_exact I Q ha hc ε⟩⟩⟩
  · obtain ⟨r₀, hr₀, _, hb₀⟩ := readPair_step hread
    obtain ⟨_, B, hB⟩ := T.rational
    intro t r hr
    funext u s s'
    have e := congrFun (congrFun (congrFun hb₀ u) s) s'
    rw [← (hB t r hr).2 u s s', (hB 0 r₀ hr₀).2 u s s', e]
    exact (checkB_row_sound I Q hc u s' s).symm
  · intro u hu s' s
    exact checkB_off_action I Q hc (by simpa [ha] using hu) s' s

section Stock

open LifecycleClickTransitions (TransitionSidecar)

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι]
  (P : LifecycleUpperTransitions.Setup ι M Bn)
  {c : SliceTables} {h : HandedDown (Fin StateN)} {r : ClickRun c P.lowerβ h}

local notation "X" => c.trialOf P.lowerβ Nat.one_pos (some h)
local notation "ρ" => P.lowerρ
local notation "η" => P.lowerη
local notation "hη" => P.lowerη_nonneg

private theorem stock_cells :
    ∃ r₀ r₁, (r.record ρ η hη).step 0 = some r₀ ∧ (r.record ρ η hη).step 1 = some r₁ ∧
      r₀.action = some r.output.action ∧ r₀.D = (X).gen.model.q₀ ∧
      r₀.B = (X).gen.model.B ∧ r₁.A = (X).gen.model.A := by
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- This reads the literal `nothing`/`said` cells of the stock record, not a
new record manufactured from its smoothing results. -/
theorem stock_read_pair (T : LifecycleAnswerRule.TypedClick P r) (C : ClickCells)
    (E : Enactment ActionN) (hC : C.Represents r) (he : E.action = r.output.action) :
    readPair T.record.trialRecord = some (E.action, (pairInputs (C.inputs E)).toReal) := by
  obtain ⟨r₀, r₁, hr₀, hr₁, ha, hd, hb, hA⟩ := stock_cells P (r := r)
  have hd' : r₀.D = (pairInputs (C.inputs E)).toReal.prior := funext fun s => (congrFun hd s).trans (hC.prior s).symm
  have hb' : r₀.B = (pairInputs (C.inputs E)).toReal.B := by
    rw [hb]
    funext u s s'
    exact (hC.stepB u s' s).symm
  have hA' : (fun s => r₁.A s r.cell) = (pairInputs (C.inputs E)).toReal.lik₁ := by
    rw [hA]
    funext s
    change (X).gen.model.A s r.cell = ((if (1 : Fin 2) = 0 then 1 else C.A s C.receipt : ℚ) : ℝ)
    simp [← hC.receipt, hC.A]
  rw [T.stored]
  simp [readPair, effectiveAt, hr₀, hr₁, r.record_rcv_zero, r.record_rcv_one,
    StepRecord.likOf, ha, ← he, hd', hb', hA']
  simp [pairInputs, PairInputs.toReal, ClickCells.inputs]

/-- These are the raw settings in the stock BL-1E/BL-3E propositions; they
are not projections out of `TypedClick` or from its normalized B. -/
def stockSettings (c : SliceTables) (rates : ForgetRates) (rate : ℝ) : RawSettings :=
  ⟨fun u s' s => c.b u s s', rates.b.val, rate⟩

def ofStock (S : TransitionSidecar) : TransitionSidecarRec := ⟨S.enacted, S.table⟩

theorem stock_enacted_recorded (T : LifecycleAnswerRule.TypedClick P r)
    {S : TransitionSidecar} (hS : S.ValidFor r T.record.facts ρ η hη) :
    (T.record.trialRecord.step 0).bind StepRecord.action = some S.enacted := by
  obtain ⟨r₀, _, hr₀, _, ha, _, _, _⟩ := stock_cells P (r := r)
  rw [T.stored, hr₀]
  exact ha.trans (congrArg some hS.2.2.2.2.2.2.2.symm)

/-- BL-1E fixes the real run statistic and raw counts, not a rational decision
projection, boxes, or a cast of each pair input. Supply these and the retained
raw attachment. Positive evidence is needed for the stock/checker comparison;
no rational casts of logs or F/G are required. -/
theorem sidecar_valid_to_rec (T : LifecycleAnswerRule.TypedClick P r)
    (hE : ∃ π, 0 < c.e.weight π) (hQ : RationalDecisionTables T.record)
    (boxes : ActionBoxes ActionN) (hb : CertifiedClick T.record boxes) (hd : ScalarPriorRecord T.record)
    (S : TransitionSidecar) (hS : S.ValidFor r T.record.facts ρ η hη)
    (A : RawSettings) (hA : (ofStock S).Attached A)
    (C : ClickCells) (hC : C.Represents r)
    (he : (C.inputs ⟨S.enacted, T.record.facts.enactmentEvidence⟩).PositiveEvidence) :
    (ofStock S).ValidFor (typedClick_to_rec P T hE hQ boxes hb hd) A := by
  let E : Enactment ActionN := ⟨S.enacted, T.record.facts.enactmentEvidence⟩
  let I := C.inputs E
  have ha : I.action = some S.enacted := rfl
  have hout : S.enacted = r.output.action := hS.2.2.2.2.2.2.2
  have hread := stock_read_pair P T C E hC hout
  refine ⟨hA, hS.1, certified_of_read (typedClick_to_rec P T hE hQ boxes hb hd) hread,
    ?_, ?_, ⟨_, hread, Or.inl ⟨pairInputs I, rfl, ?_⟩⟩⟩
  · obtain ⟨r₀, _, hr₀, _, _, _, hB₀, _⟩ := stock_cells P (r := r)
    obtain ⟨_, B, hB⟩ := hQ
    have hr₀' : T.record.trialRecord.step 0 = some r₀ := by rw [T.stored]; exact hr₀
    intro t q hq
    change T.record.trialRecord.step t = some q at hq
    funext u s s'
    rw [← (hB t q hq).2 u s s', (hB 0 r₀ hr₀').2 u s s', hB₀]
    change (X).gen.model.B u s s' = S.table.before u s' s / ∑ z, S.table.before u z s
    rw [hS.2.2.2.1]
    rfl
  · intro u hu s' s
    change S.table.pairMass u s' s = 0
    rw [hS.2.2.1]
    exact LifecycleClickTransitions.mass_off_action r u (hout ▸ hu) s' s
  · intro s' s
    change S.table.pairMass S.enacted s' s = ((pairInputs I).pair S.enacted s' s : ℝ)
    rw [hS.2.2.1, ← pair_eq I ha]
    have e := pair_sound I X (X).gen.model.A (PointReceipts.vector (startReceipts r.cell))
      (click_inputs_represent r C E hC) he S.enacted s' s
    rw [ha] at e
    rw [e, LifecycleClickTransitions.mass, hout]

/-- BL-3E's stock theorem gives the raw after-count equation on the real run.
The record endpoint additionally requires retention, rational decision tables,
boxes, and independently prescribed raw starting counts and rates. -/
theorem checkB_click_stock_to_rec (T : LifecycleAnswerRule.TypedClick P r)
    (hE : ∃ π, 0 < c.e.weight π) (hQ : RationalDecisionTables T.record)
    (boxes : ActionBoxes ActionN) (hb : CertifiedClick T.record boxes) (hd : ScalarPriorRecord T.record)
    (C : ClickCells) (E : Enactment ActionN) (Q : BRecord StateN ActionN)
    (hprov : E.provenance = T.record.facts.enactmentEvidence)
    (hact : E.action = actionEquiv (selectedSliceAction E.provenance.enacted))
    (hC : C.Represents r) (hraw : Q.RepresentsSettings (stockSettings c ρ η).before (ρ).b.val η)
    (hc : checkB (C.inputs E) Q = true) :
    Q.enactment = some E ∧
      (⟨E.action, Q.toReal⟩ : TransitionSidecarRec).ValidFor (typedClick_to_rec P T hE hQ boxes hb hd)
        (stockSettings c ρ η) := by
  obtain ⟨he, hs⟩ := checkB_click_sound r C E Q ρ η hη T.record T.stored T.step T.index
    T.adapter.2.2.2.2.2.1 T.represents hprov hact hC hraw hc
  have hout : E.action = r.output.action := hs.2.2.2.2.2.2.2
  have hread := stock_read_pair P T C E hC hout
  have hin : (C.inputs E).enactment = some ⟨E.action, T.record.facts.enactmentEvidence⟩ := by
    cases E
    simp_all [ClickCells.inputs]
  exact ⟨he, (checkB_click_sound_rec (typedClick_to_rec P T hE hQ boxes hb hd)
    (stockSettings c ρ η) (C.inputs E) Q E.action hread hin hraw hc).2⟩

/-- Exact positive for the BL-1E start path, conditional on the typed record
and the cast witnesses for the existing start turn. It is not a full cast. -/
theorem start_sidecar_valid_rec {b : ℚ} {hb0 : 0 ≤ b} {hb1 : b ≤ 1} {cell : Fin ObservationN}
    (turn : LifecycleCountSliceClick.StartTurn c P.lowerβ b hb0 hb1 cell) (facts : LifecycleClickFacts)
    (T : LifecycleAnswerRule.TypedClick P (ofStartTurn turn))
    (hT : T.record = LifecycleCountSliceClick.startClickRecord turn ρ η hη facts)
    (hE : ∃ π, 0 < c.e.weight π) (hQ : RationalDecisionTables T.record)
    (boxes : ActionBoxes ActionN) (hb : CertifiedClick T.record boxes) (hd : ScalarPriorRecord T.record)
    (C : ClickCells) (hC : C.Represents (ofStartTurn turn))
    (he : (C.inputs ⟨turn.output.action, T.record.facts.enactmentEvidence⟩).PositiveEvidence) :
    (ofStock (LifecycleClickTransitions.sidecar (ofStartTurn turn) ρ η hη)).ValidFor
      (typedClick_to_rec P T hE hQ boxes hb hd) (stockSettings c ρ η) := by
  have hbnd := T.adapter.2.2.2.2.2.1
  have hrep := T.represents
  rw [hT] at hbnd hrep
  have hs := LifecycleClickTransitions.start_sidecar_valid turn ρ η hη facts hbnd hrep
  have hf : T.record.facts = facts := congrArg (fun R => R.facts) hT
  exact sidecar_valid_to_rec P T hE hQ boxes hb hd _ (hf.symm ▸ hs) _ ⟨rfl, rfl, rfl⟩ C hC he

/-- The named existing fixture is the off-seed unanswered return at prior
`1/2`, on `(none, .low)`. We recover its existing turn, not a manufactured
stack; the conclusion at zero is conditional on supplied matching typed data. -/
theorem numeric_unanswered_positive (base : SliceTables) :
    let b₀ : (0 : ℚ) ≤ 1/2 := by norm_num
    let b₁ : (1/2 : ℚ) ≤ 1 := by norm_num
    let counts := LifecycleCountSliceClick.TablesExample.numericTables base
    let facts := LifecycleCountSliceClick.TablesExample.numericUnansweredClick
    ∃ turn : LifecycleCountSliceClick.StartTurn counts P.lowerβ (1/2) b₀ b₁ (observationEquiv (none, .low)),
      turn.output.action = actionEquiv .returnToOperator ∧
      ∀ (T : LifecycleAnswerRule.TypedClick P (ofStartTurn turn)),
        T.record = LifecycleCountSliceClick.startClickRecord turn ρ η hη facts →
        ∀ (hE : ∃ π, 0 < counts.e.weight π) (hQ : RationalDecisionTables T.record)
          (boxes : ActionBoxes ActionN) (hb : CertifiedClick T.record boxes) (hd : ScalarPriorRecord T.record)
          (C : ClickCells),
          C.Represents (ofStartTurn turn) →
          (C.inputs ⟨turn.output.action, T.record.facts.enactmentEvidence⟩).PositiveEvidence →
          (ofStock (LifecycleClickTransitions.sidecar (ofStartTurn turn) ρ η hη)).ValidFor
            (typedClick_to_rec P T hE hQ boxes hb hd) (stockSettings counts ρ η) := by
  dsimp only
  obtain ⟨turn, haction, _, _, _⟩ := LifecycleCountSliceClick.TablesExample.numeric_unanswered_instance base P.lowerβ
  exact ⟨turn, haction, fun T ht hE hQ boxes hb hd C hC he =>
    start_sidecar_valid_rec P turn _ T ht hE hQ boxes hb hd C hC he⟩

end Stock

section Plants

/-- Change one cell and repair the arithmetic, so the refusal isolates
support or smoothing rather than merely an inconsistent update equation. -/
noncomputable def replacePairCell (S : TransitionSidecarRec) (u : Fin ActionN)
    (s' s : Fin StateN) (v : ℝ) : TransitionSidecarRec :=
  let f u' z' z := if (u', z', z) = (u, s', s) then v else S.table.pairMass u' z' z
  { S with table := { S.table with
    pairMass := f
    after := fun a t' t => S.table.omega * S.table.before a t' t + S.table.eta * f a t' t } }

theorem replacePairCell_numeric (S : TransitionSidecarRec) (h : S.table.Valid)
    (u : Fin ActionN) (s' s : Fin StateN) (v : ℝ) : (replacePairCell S u s' s v).table.Valid :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ _ _ => rfl⟩

theorem unenacted_credit_refused {trial : ClickTrial} {ε : ℝ} (T : TypedClickRec trial ε)
    (A : RawSettings) (S : TransitionSidecarRec) (u : Fin ActionN) (hu : u ≠ S.enacted) :
    ¬ (replacePairCell S u 0 0 1).ValidFor T A := by
  intro h
  have e := h.off u hu 0 0
  norm_num [replacePairCell] at e

/-- Scale all starting counts but preserve the normalized B and the enacted
pair; recompute the after-counts instead of breaking the update equation. -/
noncomputable def reseed (S : TransitionSidecarRec) : TransitionSidecarRec :=
  { S with table := { S.table with
    before := fun u s' s => 2 * S.table.before u s' s
    after := fun u s' s => S.table.omega * (2 * S.table.before u s' s) + S.table.eta * S.table.pairMass u s' s } }

theorem reseed_same_norm (S : TransitionSidecarRec) : (reseed S).beforeNorm = S.beforeNorm := by
  funext u s s'
  unfold TransitionSidecarRec.beforeNorm
  change (2 * S.table.before u s' s) / (∑ z, 2 * S.table.before u z s) = _
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem reseed_individually_valid {trial : ClickTrial} {ε : ℝ} {T : TypedClickRec trial ε}
    {A : RawSettings} {S : TransitionSidecarRec} (h : S.ValidFor T A) :
    (reseed S).ValidFor T { A with before := fun u s' s => 2 * A.before u s' s } := by
  refine ⟨⟨?_, h.attached.omega, h.attached.eta⟩, ?_, h.certified,
    fun t r hr => (h.row t r hr).trans (reseed_same_norm S).symm, h.off, h.pair⟩
  · change (fun u s' s => 2 * S.table.before u s' s) = fun u s' s => 2 * A.before u s' s
    rw [h.attached.before]
  · obtain ⟨hw, hw₁, he, hp, _⟩ := h.numeric
    exact ⟨hw, hw₁, he, fun u s' s => mul_pos (by norm_num) (hp u s' s), fun _ _ _ => rfl⟩

theorem reseed_carry_refused {trial trial' : ClickTrial} {ε : ℝ}
    {T : TypedClickRec trial ε} {T' : TypedClickRec trial' ε} {A A' : RawSettings}
    {S S' : TransitionSidecarRec} (h : ValidConsecutiveB T T' A A' S S') :
    ¬ ValidConsecutiveB T T' A { A' with before := fun u s' s => 2 * A'.before u s' s } S (reseed S') := by
  intro hbad
  have hp := h.2.1.numeric.2.2.2.1 0 0 0
  have e := congrFun (congrFun (congrFun (hbad.2.2.trans h.2.2.symm) 0) 0) 0
  change 2 * S'.table.before 0 0 0 = S'.table.before 0 0 0 at e
  linarith

theorem exact_pair_mismatch_refused {trial : ClickTrial} {ε : ℝ} (T : TypedClickRec trial ε)
    (A : RawSettings) (S : TransitionSidecarRec) (I : PairInputs StateN ActionN ℝ)
    (hread : readPair T.record.trialRecord = some (S.enacted, I))
    (hcast : ∃ Q : PairInputs StateN ActionN ℚ, Q.toReal = I) :
    ¬ (replacePairCell S S.enacted 0 0 (I.pair S.enacted 0 0 + 1)).ValidFor T A := by
  intro h
  obtain ⟨J, hj, hc⟩ := h.pair
  change readPair T.record.trialRecord = some (S.enacted, J) at hj
  have e : I = J := congrArg Prod.snd (Option.some.inj (hread.symm.trans hj))
  subst J
  rcases hc with ⟨Q, hQ, hp⟩ | ⟨hn, _⟩
  · have ee := hp 0 0
    change (if (S.enacted, (0 : Fin StateN), (0 : Fin StateN)) = (S.enacted, 0, 0) then
      I.pair S.enacted 0 0 + 1 else S.table.pairMass S.enacted 0 0) = (Q.pair S.enacted 0 0 : ℝ) at ee
    rw [if_pos rfl, ← PairInputs.pair_toReal, hQ] at ee
    linarith
  · exact hn hcast

theorem fallback_pair_gap_refused {trial : ClickTrial} {ε : ℝ} (T : TypedClickRec trial ε)
    (A : RawSettings) (S : TransitionSidecarRec) (I : PairInputs StateN ActionN ℝ)
    (hread : readPair T.record.trialRecord = some (S.enacted, I))
    (hcast : ¬ ∃ Q : PairInputs StateN ActionN ℚ, Q.toReal = I) :
    ¬ (replacePairCell S S.enacted 0 0 (I.pair S.enacted 0 0 + (max ε 0 + 1))).ValidFor T A := by
  intro h
  obtain ⟨J, hj, hc⟩ := h.pair
  change readPair T.record.trialRecord = some (S.enacted, J) at hj
  have e : I = J := congrArg Prod.snd (Option.some.inj (hread.symm.trans hj))
  subst J
  rcases hc with ⟨Q, hQ, _⟩ | ⟨_, hp⟩
  · exact hcast ⟨Q, hQ⟩
  · have ee := hp 0 0
    change |(if (S.enacted, (0 : Fin StateN), (0 : Fin StateN)) = (S.enacted, 0, 0) then
      I.pair S.enacted 0 0 + (max ε 0 + 1) else S.table.pairMass S.enacted 0 0) - I.pair S.enacted 0 0| ≤ ε at ee
    rw [if_pos rfl, add_sub_cancel_left] at ee
    have hε := le_max_left ε (0 : ℝ)
    have hz := le_max_right ε (0 : ℝ)
    rw [abs_of_pos (by linarith)] at ee
    linarith

end Plants

#print axioms readPair_step
#print axioms TransitionSidecarRec.ValidFor.raw_norm
#print axioms TransitionSidecarRec.ValidFor.enacted_recorded
#print axioms checkB_pair_exact
#print axioms checkB_off_action
#print axioms certified_of_read
#print axioms checkB_click_sound_rec
#print axioms checkCarryB_sound_rec
#print axioms stock_enacted_recorded
#print axioms sidecar_valid_to_rec
#print axioms checkB_click_stock_to_rec
#print axioms start_sidecar_valid_rec
#print axioms numeric_unanswered_positive
#print axioms replacePairCell_numeric
#print axioms unenacted_credit_refused
#print axioms reseed_same_norm
#print axioms reseed_individually_valid
#print axioms reseed_carry_refused
#print axioms exact_pair_mismatch_refused
#print axioms fallback_pair_gap_refused

end DarkTower.WarMachine.LifecycleClickTransitionRec
