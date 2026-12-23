import DarkTower.WarMachine.LifecycleUpperTransitions

/-!
# Exact rational checker for H=1 enacted transition learning

The checker recomputes both smoothed marginals from independently supplied
trial cells. It does not use the claimed pair to compute the after-counts.
Soundness needs a cast of those cells, the actual raw before-counts and the
configured rates. Neither the pair nor the after-counts are assumed.
-/

namespace DarkTower.WarMachine.LifecycleTransitionCheck

open scoped BigOperators
open DarkTower.AIF DarkTower.AIF.PolicyPrecision
open LifecycleTurn LifecycleClickModel LifecycleClickLevel LifecycleCountSlice
open LifecycleCountSliceGeneral LifecycleCountSliceStart LifecycleUpper

/-- A separately retained enactment. On an upper record its provenance is
that of the actual following lower click, and its index is the upper index. -/
structure Enactment (nU : ℕ) where
  action : Fin nU
  provenance : EnactmentEvidence
  deriving DecidableEq

/-- Effective likelihoods for steps 0 and 1 suffice for exact smoothing.
The point-click adapter below derives these from the actual receipt and A. -/
structure Inputs (nS nU : ℕ) where
  prior : Fin nS → ℚ
  likelihood : Fin 2 → Fin nS → ℚ
  stepB : Fin nU → Fin nS → Fin nS → ℚ
  enactment : Option (Enactment nU)

/-- All transition tables in this module are in record order `u s' s`. -/
structure BRecord (nS nU : ℕ) where
  enactment : Option (Enactment nU)
  before : Fin nU → Fin nS → Fin nS → ℚ
  after : Fin nU → Fin nS → Fin nS → ℚ
  omega : ℚ
  eta : ℚ
  pairMass : Fin nU → Fin nS → Fin nS → ℚ

variable {nS nU : ℕ}

def Inputs.action (I : Inputs nS nU) : Option (Fin nU) := I.enactment.map Enactment.action

def Inputs.forward₀ (I : Inputs nS nU) (s : Fin nS) : ℚ := I.likelihood 0 s * I.prior s

def Inputs.forward₁ (I : Inputs nS nU) (a : Fin nU) (s' : Fin nS) : ℚ :=
  I.likelihood 1 s' * ∑ s, I.stepB a s' s * I.forward₀ s

def Inputs.backward₀ (I : Inputs nS nU) (a : Fin nU) (s : Fin nS) : ℚ :=
  ∑ s', I.stepB a s' s * I.likelihood 1 s'

def Inputs.evidence (I : Inputs nS nU) (a : Fin nU) : ℚ := ∑ s', I.forward₁ a s'

def Inputs.pair (I : Inputs nS nU) (u : Fin nU) (s' s : Fin nS) : ℚ :=
  match I.action with
  | none => 0
  | some a => if u = a then
      (I.forward₁ a s' / I.evidence a) * (I.forward₀ s * I.backward₀ a s / I.evidence a)
    else 0

def Inputs.PositiveEvidence (I : Inputs nS nU) : Prop :=
  ∀ a, I.action = some a → 0 < I.evidence a

instance (I : Inputs nS nU) : Decidable I.PositiveEvidence := by
  unfold Inputs.PositiveEvidence
  infer_instance

/-- At stop 0 there is no transition to smooth. On an active transition the
pair is recomputed from the prior, B and the two effective likelihoods. -/
def Checks (I : Inputs nS nU) (R : BRecord nS nU) : Prop :=
  R.enactment = I.enactment ∧ I.PositiveEvidence ∧ 0 < R.omega ∧ R.omega ≤ 1 ∧ 0 ≤ R.eta ∧
  (∀ s, 0 ≤ I.prior s) ∧ (∀ t s, 0 ≤ I.likelihood t s) ∧
  (∀ u s' s, 0 < R.before u s' s ∧ 0 < R.after u s' s ∧
    R.before u s' s / (∑ z, R.before u z s) = I.stepB u s' s ∧
    R.pairMass u s' s = I.pair u s' s ∧
    R.after u s' s = R.omega * R.before u s' s + R.eta * I.pair u s' s)

instance (I : Inputs nS nU) (R : BRecord nS nU) : Decidable (Checks I R) := by
  unfold Checks
  infer_instance

def checkB (I : Inputs nS nU) (R : BRecord nS nU) : Bool := decide (Checks I R)

def checkCarryB (R R' : BRecord nS nU) : Bool :=
  decide (∀ u s' s, R'.before u s' s = R.after u s' s)

def BRecord.toReal (R : BRecord nS nU) : LearnedTransitions nS nU where
  before := fun u s' s => R.before u s' s
  after := fun u s' s => R.after u s' s
  omega := R.omega
  eta := R.eta
  pairMass := fun u s' s => R.pairMass u s' s

theorem checkCarryB_sound (R R' : BRecord nS nU) (hc : checkCarryB R R' = true) :
    R'.toReal.before = R.toReal.after := by
  have h : ∀ u s' s, R'.before u s' s = R.after u s' s := of_decide_eq_true hc
  funext u s' s
  exact congrArg (fun q : ℚ => (q : ℝ)) (h u s' s)

theorem checkB_numeric_sound (I : Inputs nS nU) (R : BRecord nS nU) (hc : checkB I R = true) :
    R.toReal.Valid := by
  obtain ⟨_, _, ho, ho1, hη, _, _, hcell⟩ : Checks I R := of_decide_eq_true hc
  unfold LearnedTransitions.Valid BRecord.toReal
  dsimp only
  refine ⟨by exact_mod_cast ho, by exact_mod_cast ho1, by exact_mod_cast hη,
    fun u s' s => ?_, fun u s' s => ?_⟩
  · exact_mod_cast (hcell u s' s).1
  · have he := (hcell u s' s).2.2.2
    rw [← he.1] at he
    exact_mod_cast he.2

/-- The supplied normalized step cells equal the cast raw rows after
normalization. This is separate from checking the count update. -/
theorem checkB_row_sound (I : Inputs nS nU) (R : BRecord nS nU) (hc : checkB I R = true)
    (u s' s) : R.toReal.before u s' s / (∑ z, R.toReal.before u z s) = (I.stepB u s' s : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, hcell⟩ : Checks I R := of_decide_eq_true hc
  have he := congrArg (fun q : ℚ => (q : ℝ)) (hcell u s' s).2.2.1
  simpa only [BRecord.toReal, Rat.cast_div, Rat.cast_sum] using he

section Smoothing

variable {nO : ℕ} {Ω : Type*} [Fintype Ω]
  (I : Inputs nS nU) (x : Trial (Fin nS) (Fin nO) (Fin nU) 1)
  (K : Fin nS → Ω → ℝ) (ξ : ℕ → Ω → ℝ)

/-- Cast the *inputs* to the actual real trial. In a zero-step upper stop the
step-1 likelihood was unused, and need not be represented. -/
structure Inputs.Represents : Prop where
  prior : ∀ s, (I.prior s : ℝ) = x.gen.model.q₀ s
  stepB : ∀ u s' s, (I.stepB u s' s : ℝ) = x.gen.model.B u s s'
  likelihood₀ : ∀ s, (I.likelihood 0 s : ℝ) = softLikelihood K (ξ 0) s
  likelihood₁ : ∀ a, I.action = some a → ∀ s,
    (I.likelihood 1 s : ℝ) = softLikelihood K (ξ 1) s

local notation "Aξ" => Trial.streamLikelihood K ξ
local notation "Bₐ" a => fun t => x.gen.model.B (x.actionAt (fun _ => a) t)

/-- The checker computes the same statistic as the real learner, without a
premise about the smoothed marginals, the pair, or the after-counts. -/
theorem pair_sound (hI : I.Represents x K ξ) (he : I.PositiveEvidence) (u s' s) :
    (I.pair u s' s : ℝ) = LifecycleClickTransitions.oneStepPairMass x K ξ I.action u s' s := by
  unfold Inputs.pair LifecycleClickTransitions.oneStepPairMass
  cases ha : I.action with
  | none => norm_num
  | some a =>
    simp only
    split_ifs with hu
    · subst u
      have hact : x.actionAt (fun _ => a) 0 = a := by simp [Trial.actionAt, PolicyRollout.policySeq]
      have hf₀ (t : Fin nS) : (I.forward₀ t : ℝ) = Smoothing.fwd Aξ (Bₐ a) x.gen.model.q₀ id 0 t := by
        simp [Inputs.forward₀, Smoothing.fwd, Trial.streamLikelihood, hI.prior, hI.likelihood₀]
      have hf₁ (t : Fin nS) : (I.forward₁ a t : ℝ) = Smoothing.fwd Aξ (Bₐ a) x.gen.model.q₀ id 1 t := by
        simp [Inputs.forward₁, Smoothing.fwd, Trial.streamLikelihood, hI.likelihood₁ a ha, hI.stepB, hf₀, hact]
      have hb₀ (t : Fin nS) : (I.backward₀ a t : ℝ) = Smoothing.bwd Aξ (Bₐ a) id 1 0 t := by
        simp [Inputs.backward₀, Smoothing.bwd, Trial.streamLikelihood, hI.likelihood₁ a ha, hI.stepB, hact]
      have hE : (I.evidence a : ℝ) = Smoothing.evidence Aξ (Bₐ a) x.gen.model.q₀ id 1 := by
        simp [Inputs.evidence, Smoothing.evidence, hf₁]
      have hEpos : 0 < (I.evidence a : ℝ) := by exact_mod_cast he a ha
      have hne : Smoothing.evidence Aξ (Bₐ a) x.gen.model.q₀ id 1 ≠ 0 := hE ▸ hEpos.ne'
      simp only [Rat.cast_mul, Rat.cast_div, hE, hf₀, hf₁, hb₀, Trial.softSmoothedMassUpTo]
      norm_num [hne, Smoothing.smoothed, Smoothing.bwd]
    · norm_num

end Smoothing

/-- The raw starting counts and configured rates are independent facts of the
run. In particular, normalized B cannot identify the scale of raw rows. -/
structure BRecord.RepresentsSettings (R : BRecord nS nU)
    (before : Fin nU → Fin nS → Fin nS → ℝ) (omega eta : ℝ) : Prop where
  before_eq : R.toReal.before = before
  omega_eq : R.toReal.omega = omega
  eta_eq : R.toReal.eta = eta

theorem checked_pair (I : Inputs nS nU) (R : BRecord nS nU)
    {nO : ℕ} {Ω : Type*} [Fintype Ω] (x : Trial (Fin nS) (Fin nO) (Fin nU) 1)
    (K : Fin nS → Ω → ℝ) (ξ : ℕ → Ω → ℝ) (hI : I.Represents x K ξ)
    (hc : checkB I R = true) :
    R.toReal.pairMass = LifecycleClickTransitions.oneStepPairMass x K ξ I.action := by
  obtain ⟨_, he, _, _, _, _, _, hcell⟩ : Checks I R := of_decide_eq_true hc
  funext u s' s
  exact (congrArg (fun q : ℚ => (q : ℝ)) (hcell u s' s).2.2.2.1).trans
    (pair_sound I x K ξ hI he u s' s)

/-- The executable point-click adapter reads no likelihood at step 0 and
reads the actual receipt cell's column of A at step 1. -/
structure ClickCells where
  prior : Fin StateN → ℚ
  receipt : Fin ObservationN
  A : Fin StateN → Fin ObservationN → ℚ
  stepB : Fin ActionN → Fin StateN → Fin StateN → ℚ

def ClickCells.inputs (C : ClickCells) (E : Enactment ActionN) : Inputs StateN ActionN where
  prior := C.prior
  likelihood := fun t s => if t = 0 then 1 else C.A s C.receipt
  stepB := C.stepB
  enactment := some E

section Click

variable {c : SliceTables} {β : PolicyTemperature} {h : HandedDown (Fin StateN)}
  (r : ClickRun c β h) (C : ClickCells)

local notation "X" => c.trialOf β Nat.one_pos (some h)
local notation "ξ" => PointReceipts.vector (startReceipts r.cell)

structure ClickCells.Represents : Prop where
  prior : ∀ s, (C.prior s : ℝ) = (X).gen.model.q₀ s
  receipt : C.receipt = r.cell
  A : ∀ s o, (C.A s o : ℝ) = (X).gen.model.A s o
  stepB : ∀ u s' s, (C.stepB u s' s : ℝ) = (X).gen.model.B u s s'

theorem click_inputs_represent (E : Enactment ActionN) (hC : C.Represents r) :
    (C.inputs E).Represents X (X).gen.model.A ξ where
  prior := hC.prior
  stepB := hC.stepB
  likelihood₀ := fun s => by simp [ClickCells.inputs, startReceipts, PointReceipts.vector, softLikelihood]
  likelihood₁ := fun _ _ s => by
    simp only [ClickCells.inputs, show (1 : Fin 2) ≠ 0 by decide, if_false, hC.receipt, hC.A]
    rw [PointReceipts.vector_some _ (startReceipts_one _)]
    exact (softLikelihood_point _ _ _).symm

/-- The executable check certifies the real BL-1E sidecar. The supplied
enactment is tied to the independently represented stock click, while the
stored statistic and after-counts are consequences of the check. -/
theorem checkB_click_sound (E : Enactment ActionN) (Q : BRecord StateN ActionN)
    (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η) (R : LifecycleClickTransitions.ClickRecord)
    (hrecord : R.trialRecord = r.record ρ η hη) (hstep : R.step = 1) (hindex : R.actionIndex = id)
    (hb : BoundaryValid R.facts)
    (hrep : ModelRecordRepresentsTrial X (fun t p => stateEquiv (t, p))
      (fun v k => observationEquiv (v, k)) actionEquiv R)
    (hprov : E.provenance = R.facts.enactmentEvidence)
    (hact : E.action = actionEquiv (selectedSliceAction E.provenance.enacted))
    (hC : C.Represents r) (hQ : Q.RepresentsSettings (fun u s' s => c.b u s s') ρ.b.val η)
    (hc : checkB (C.inputs E) Q = true) :
    Q.enactment = some E ∧
      (⟨E.action, Q.toReal⟩ : LifecycleClickTransitions.TransitionSidecar).ValidFor r R.facts ρ η hη := by
  have hchecked : Checks (C.inputs E) Q := of_decide_eq_true hc
  have hbound : E.action = actionEquiv (selectedSliceAction R.facts.enactedAction) := by
    rw [hact, hprov, hb.2.2.2.2.1]
  have hr : E.action = r.output.action := hbound.trans
    (LifecycleClickTransitions.output_action_eq_enacted r ρ η hη R hrecord hstep hindex hb hrep).symm
  have hpair := checked_pair (C.inputs E) Q X (X).gen.model.A ξ (click_inputs_represent r C E hC) hc
  change Q.toReal.pairMass = LifecycleClickTransitions.oneStepPairMass X (X).gen.model.A ξ
    (some E.action) at hpair
  rw [hr] at hpair
  have hv := checkB_numeric_sound (C.inputs E) Q hc
  refine ⟨hchecked.1, hv, hbound, hpair, hQ.before_eq, ?_, hQ.omega_eq, hQ.eta_eq, hr⟩
  funext u s' s
  change Q.toReal.after u s' s = _
  rw [hv.2.2.2.2, hQ.omega_eq, hQ.before_eq, hQ.eta_eq, hpair]
  rfl

end Click

section Upper

open LifecycleUpperTransitions (Setup Run UpperTables)

variable {ι M Bn : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

local instance : Nonempty (UpperState ι) := ⟨(Classical.choice ‹Nonempty ι›, fun _ => .holds)⟩
local instance : Nonempty (UpperObservation ι) := ⟨(Classical.choice ‹Nonempty ι›, .holds, false)⟩
local instance : NeZero (UpperStateN ι) := ⟨Fintype.card_ne_zero⟩
local instance : NeZero (UpperObservationN ι) := ⟨Fintype.card_ne_zero⟩

variable {K : Setup ι M Bn} {c : LifecycleUpperTransitions.State ι}
  {h : HandedDown (Fin (UpperStateN ι))}

/-- Upper provenance comes from the actual following lower click, and the
upper index from the witnessed upper turn. At stop 0 there is no enactment. -/
noncomputable def upperEnactment (R : Run K c h) : Option (Enactment (UpperActionN ι)) :=
  if hs : 0 < R.stock.halt.stop then some ⟨(R.stock.halt.turn 0 hs).action,
    (R.execution hs).record.facts.enactmentEvidence⟩ else none

noncomputable def BRecord.toUpperSidecar (Q : BRecord (UpperStateN ι) (UpperActionN ι)) :
    LifecycleUpperTransitions.Sidecar ι := ⟨Q.enactment.map Enactment.action, Q.toReal⟩

local notation "X" => Concentrations.trialOf (Prod.fst c) K.β Nat.one_pos (some h)
local notation "J" => K.link.join (S₂ := Fin (UpperStateN ι))

/-- The same rational kernel checks this upper sidecar when the two effective
likelihood vectors admit an exact rational representation. For a soft upper
receipt this is a genuine additional cast premise, not implied by rational A
and rational receipt weights alone. -/
theorem checkB_upper_sound (R : Run K c h)
    (I : Inputs (UpperStateN ι) (UpperActionN ι)) (Q : BRecord (UpperStateN ι) (UpperActionN ι))
    (hE : I.enactment = upperEnactment R)
    (hI : I.Represents X ((J).kernel (X).gen.model.A) (fun t => (J).up (R.stock.passedState t)))
    (hQ : Q.RepresentsSettings (fun u s' s => c.1.b u s s') K.ρ.b.val K.η)
    (hc : checkB I Q = true) : Q.toUpperSidecar.ValidFor R := by
  have hv := checkB_numeric_sound I Q hc
  have hchecked : Checks I Q := of_decide_eq_true hc
  have ha : I.action = LifecycleUpperTransitions.enacted R := by
    unfold Inputs.action
    rw [hE]
    unfold upperEnactment LifecycleUpperTransitions.enacted
    split_ifs <;> rfl
  have hpair := checked_pair I Q X ((J).kernel (X).gen.model.A) (fun t => (J).up (R.stock.passedState t)) hI hc
  rw [ha] at hpair
  refine ⟨hv, ?_, hpair, hQ.before_eq, ?_, hQ.omega_eq, hQ.eta_eq⟩
  · change Q.enactment.map Enactment.action = LifecycleUpperTransitions.enacted R
    rw [hchecked.1]
    exact ha
  · funext u s' s
    change Q.toReal.after u s' s = _
    rw [hv.2.2.2.2, hQ.omega_eq, hQ.before_eq, hQ.eta_eq, hpair]
    rfl

omit [Nonempty ι] in
theorem checkCarryB_upper_sound (Q Q' : BRecord (UpperStateN ι) (UpperActionN ι))
    (hc : checkCarryB Q Q' = true) :
    LifecycleUpperTransitions.CarriesB Q.toUpperSidecar Q'.toUpperSidecar := checkCarryB_sound Q Q' hc

end Upper


/-! The following are concrete prepared mutations against the executable
checker, not observations about a live producer. Both action rows are the
same on purpose: swapping the action can pass the exact arithmetic even if
the verifier redoes the smoothing, so the independent binding is tested. -/
namespace Examples

private def provenance : EnactmentEvidence :=
  ⟨.attemptFill "checked-residual", .attemptFill "checked-residual", "checked-commit", none⟩

private def act : Enactment 2 := ⟨0, provenance⟩
private def wrong : Enactment 2 := ⟨1, provenance⟩

private def cells : Inputs 2 2 where
  prior := fun s => if s = 0 then 1 / 3 else 2 / 3
  likelihood := fun t s => if t = 0 then 1 else if s = 0 then 1 / 4 else 3 / 4
  stepB := fun _ s' s => if s' = s then 3 / 4 else 1 / 4
  enactment := some act

private def counts (_ : Fin 2) (s' s : Fin 2) : ℚ := if s' = s then 3 else 1

/-- Independent hand-computed statistic: m₁ = (5,21)/26, m₀ = (3,10)/13. -/
private def expectedPair (u s' s : Fin 2) : ℚ := if u = 0 then
  if s' = 0 then (if s = 0 then 15 / 338 else 50 / 338)
  else (if s = 0 then 63 / 338 else 210 / 338)
  else 0

private def withPair (Q : BRecord 2 2) (pair : Fin 2 → Fin 2 → Fin 2 → ℚ) : BRecord 2 2 :=
  { Q with
    pairMass := pair
    after := fun u s' s => Q.omega * Q.before u s' s + Q.eta * pair u s' s }

private def good : BRecord 2 2 where
  enactment := some act
  before := counts
  after := fun u s' s => (3 / 4) * counts u s' s + (1 / 2) * expectedPair u s' s
  omega := 3 / 4
  eta := 1 / 2
  pairMass := expectedPair

theorem positive_fixture : checkB cells good = true := by decide +kernel

private def offAction : BRecord 2 2 := withPair good
  (fun u s' s => if (u, s', s) = (1, 0, 0) then 1 else good.pairMass u s' s)

theorem off_action_refused : checkB cells offAction = false := by decide +kernel

theorem off_action_arithmetic_survives :
    ∀ u s' s, offAction.after u s' s = offAction.omega * offAction.before u s' s +
      offAction.eta * offAction.pairMass u s' s := by decide +kernel

private def swapped : BRecord 2 2 := withPair { good with enactment := some wrong }
  (fun u s' s => if u = 1 then expectedPair 0 s' s else 0)

theorem wrong_enactment_refused : checkB cells swapped = false := by decide +kernel

/-- Exactly the same mutation would pass if the independent field were also
forged. Hence arithmetic, smoothing and raw rows are not the reason it fails. -/
theorem swapped_only_fails_trusted_binding :
    checkB { cells with enactment := some wrong } swapped = true := by decide +kernel

theorem forged_provenance_refused :
    checkB cells { good with enactment := some { act with
      provenance := { provenance with groundedCommit := "wrong-commit" } } } = false := by decide +kernel

private def badAfter : BRecord 2 2 := { good with
  after := fun u s' s => if (u, s', s) = (0, 0, 0) then good.after u s' s + 1 else good.after u s' s }

theorem wrong_after_refused : checkB cells badAfter = false := by decide +kernel

theorem wrong_row_refused :
    let I := { cells with stepB := fun _ _ _ => 1 / 2 }
    checkB I (withPair good I.pair) = false := by decide +kernel

theorem zero_evidence_refused :
    let I := { cells with likelihood := fun t _ => if t = 0 then 1 else 0 }
    checkB I (withPair good I.pair) = false := by decide +kernel

private def nextCells (before : Fin 2 → Fin 2 → Fin 2 → ℚ) : Inputs 2 2 :=
  { cells with stepB := fun u s' s => before u s' s / (∑ z, before u z s) }

private def nextRecord (before : Fin 2 → Fin 2 → Fin 2 → ℚ) : BRecord 2 2 :=
  withPair { good with before := before } (nextCells before).pair

theorem carry_positive_fixture : checkCarryB good (nextRecord good.after) = true := by decide +kernel

theorem reseed_individually_valid : checkB (nextCells counts) (nextRecord counts) = true := by decide +kernel

theorem carry_reseed_refused : checkCarryB good (nextRecord counts) = false := by decide +kernel

private def scaled (u s' s : Fin 2) : ℚ :=
  if u = 0 ∧ s = 0 then 2 * good.after u s' s else good.after u s' s

theorem scaled_row_same_normalized_B :
    ∀ u s' s, (nextCells scaled).stepB u s' s = (nextCells good.after).stepB u s' s := by decide +kernel

theorem scaled_individually_valid : checkB (nextCells scaled) (nextRecord scaled) = true := by decide +kernel

theorem carry_scaled_refused : checkCarryB good (nextRecord scaled) = false := by decide +kernel

private def stopZero : Inputs 2 2 := { cells with enactment := none }

theorem stop_zero_forgets_only :
    checkB stopZero (withPair { good with enactment := none } (fun _ _ _ => 0)) = true := by decide +kernel

end Examples

#print axioms pair_sound
#print axioms checkB_click_sound
#print axioms checkB_upper_sound
#print axioms checkCarryB_upper_sound
#print axioms Examples.positive_fixture


end DarkTower.WarMachine.LifecycleTransitionCheck
