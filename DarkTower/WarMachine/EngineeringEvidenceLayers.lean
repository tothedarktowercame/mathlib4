import Mathlib.Tactic

/-!
# Engineering evidence layers for R12

These are engineering invariants of the runner with no literature derivation.
The searched active-inference literature discusses model evidence, empirical
priors, and higher-level evidence, but does not state the separation between a
model's own later realisation and an independently witnessed outcome used here.

The sole source for the separation is the R12(b) catalogue sentence in
`p4ng/sec-catalog.tex`, “Its evidence keeps two layers apart: the model against
its own later scores, which never counts as evidence of value, and the model
against outcomes it did not produce, which alone does.”

This module states the labels and structural scan performed by
`futon2.aif.calibration-cycle`. It does not state the slower-loop inference of
R12(a), which the click does not perform.
-/

namespace DarkTower.WarMachine.EngineeringEvidenceLayers

/-- The two evidence-pair kinds named by `calibration-cycle/layer-1-label` and
`calibration-cycle/layer-2-not-available`. -/
inductive EvidenceLayer where
  | predictionAgainstModelRealisation
  | predictionAgainstIndependentOutcome
  deriving DecidableEq, Repr

/-- Labels carried by an R12 layer result. -/
inductive EvidenceLabel where
  | neverValueEvidence
  | valueEvidence
  | notAvailable
  deriving DecidableEq, Repr

/-- The three observations `check-apparatus` distinguishes for `:available?`:
absent, present but non-Boolean, or a Boolean value. -/
inductive AvailabilityObservation where
  | missing
  | nonBoolean
  | boolean (value : Bool)
  deriving DecidableEq, Repr

/-- Facts observed outside this model. `eligibleIndependentPair` stands for
the prospective eligibility check which `layer-2-not-available` says has no
eligible pair today. Other fields stand for the observations consumed by
`calibration-cycle/check-apparatus`; none is silently defaulted. -/
structure ObservedApparatus where
  eligibleIndependentPair : Bool
  scanIsMap : Bool
  availability : AvailabilityObservation
  perClassIsMap : Bool
  everyPosteriorNumeric : Bool
  reportedClassCount : Option Nat
  observedClassCount : Nat
  deriving DecidableEq, Repr

/-- The labels assigned by the R12 apparatus return. Layer 1 is invariantly
never-value-evidence. Layer 2 is value evidence exactly in the prospective
case where an eligible independent pair has been observed; otherwise it is
not available, which is the case recorded by the current Clojure constant. -/
def layerLabel (o : ObservedApparatus) : EvidenceLayer → EvidenceLabel
  | .predictionAgainstModelRealisation => .neverValueEvidence
  | .predictionAgainstIndependentOutcome =>
      if o.eligibleIndependentPair then .valueEvidence else .notAvailable

theorem layer_one_never_value_evidence (o : ObservedApparatus) :
    layerLabel o .predictionAgainstModelRealisation = .neverValueEvidence := by
  rfl

theorem layer_two_value_evidence_iff (o : ObservedApparatus) :
    layerLabel o .predictionAgainstIndependentOutcome = .valueEvidence ↔
      o.eligibleIndependentPair = true := by
  simp [layerLabel]

theorem layer_two_not_available_iff (o : ObservedApparatus) :
    layerLabel o .predictionAgainstIndependentOutcome = .notAvailable ↔
      o.eligibleIndependentPair = false := by
  simp [layerLabel]

/-- No observed apparatus field can promote Layer 1: changing every field
leaves its label unchanged. -/
theorem layer_one_label_independent (a b : ObservedApparatus) :
    layerLabel a .predictionAgainstModelRealisation =
      layerLabel b .predictionAgainstModelRealisation := by
  rfl

/-- Structural outcomes of `calibration-cycle/check-apparatus`. -/
inductive ApparatusCheck where
  | approveUnavailable
  | approveAvailable (classCount : Nat)
  | refuseScanNotMap
  | refuseMissingAvailability
  | refuseAvailabilityNotBoolean
  | refuseMissingPerClass
  | refuseNonnumericPosterior
  | refuseCountMismatch
  deriving DecidableEq, Repr

/-- Exact structural decision order of `calibration-cycle/check-apparatus`.
An unavailable Boolean scan is an approved negative result. A missing reported
class count is consistent; a present one must equal the observed map count. -/
def checkApparatus (o : ObservedApparatus) : ApparatusCheck :=
  if !o.scanIsMap then .refuseScanNotMap
  else match o.availability with
    | .missing => .refuseMissingAvailability
    | .nonBoolean => .refuseAvailabilityNotBoolean
    | .boolean false => .approveUnavailable
    | .boolean true =>
        if !o.perClassIsMap then .refuseMissingPerClass
        else if !o.everyPosteriorNumeric then .refuseNonnumericPosterior
        else match o.reportedClassCount with
          | some n => if n = o.observedClassCount then
              .approveAvailable o.observedClassCount else .refuseCountMismatch
          | none => .approveAvailable o.observedClassCount

def ApparatusCheck.approved : ApparatusCheck → Bool
  | .approveUnavailable | .approveAvailable _ => true
  | _ => false

/-- Field-level characterisation of structural approval. -/
theorem checkApparatus_approved_iff (o : ObservedApparatus) :
    (checkApparatus o).approved = true ↔
      o.scanIsMap = true ∧
        ((o.availability = .boolean false) ∨
          (o.availability = .boolean true ∧ o.perClassIsMap = true ∧
            o.everyPosteriorNumeric = true ∧
            (o.reportedClassCount = none ∨
              o.reportedClassCount = some o.observedClassCount))) := by
  rcases o with ⟨eligible, scan, avail, perClass, numeric, reported, observed⟩
  cases scan <;> cases avail <;> simp [checkApparatus, ApparatusCheck.approved]
  case boolean value =>
    cases value <;> cases perClass <;> cases numeric <;> cases reported <;>
      simp [checkApparatus, ApparatusCheck.approved]
    split <;> simp_all
    all_goals aesop

private def admittedFixture : ObservedApparatus :=
  ⟨false, true, .boolean true, true, true, some 2, 2⟩

example : checkApparatus admittedFixture = .approveAvailable 2 := by decide
example : checkApparatus { admittedFixture with scanIsMap := false } = .refuseScanNotMap := by decide
example : checkApparatus { admittedFixture with availability := .missing } =
    .refuseMissingAvailability := by decide
example : checkApparatus { admittedFixture with availability := .nonBoolean } =
    .refuseAvailabilityNotBoolean := by decide
example : checkApparatus { admittedFixture with perClassIsMap := false } =
    .refuseMissingPerClass := by decide
example : checkApparatus { admittedFixture with everyPosteriorNumeric := false } =
    .refuseNonnumericPosterior := by decide
example : checkApparatus { admittedFixture with reportedClassCount := some 3 } =
    .refuseCountMismatch := by decide

/-- `scan-r12-apparatus` followed by `admit-apparatus!` reads and structurally
admits an artifact but performs no hyperparameter update. This identity is the
current Clojure behavior, not a claim that R12(a) is met. -/
def admittedStateAfterScan {HyperparameterState : Type}
    (before : HyperparameterState) (_ : ObservedApparatus) : HyperparameterState := before

theorem admitted_state_after_scan_eq_before {HyperparameterState : Type}
    (before : HyperparameterState) (o : ObservedApparatus) :
    admittedStateAfterScan before o = before := by
  rfl

end DarkTower.WarMachine.EngineeringEvidenceLayers
