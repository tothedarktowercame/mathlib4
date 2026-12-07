import DarkTower.WarMachine.ChannelFintype

/-!
# Engineering observation envelope

This is an engineering module stating what
`futon2.aif.observation/observation-envelope` returns. It is not a literature
derivation. Da Costa et al. (2020), `refs/dacosta2020.txt:1273-1281`, describe
multiple outcome modalities linked to hidden states by the likelihood mapping
`A`; they say nothing about a missing value, source paths, or a zero default.
The fourteen scalar readings below are not shown to be those outcome
modalities.

The Clojure function performs no normalisation and no numeric check. Its values
therefore include nonnumeric EDN values and numbers outside `[0, 1]`. This file
states only the pure envelope boundary: it does not state `observe`,
`sense->vector`, or any other observation grain.
-/

namespace DarkTower.WarMachine.EngineeringObservationEnvelope

open DarkTower.WarMachine.Holes

/-- The value kinds exercised at the envelope boundary. Numbers are rational
so the branch fixtures are closed computations. -/
inductive EdnValue where
  | number (value : ℚ)
  | text (value : String)
  | keyword (value : String)
  | boolean (value : Bool)
  | null
  deriving DecidableEq, Repr

abbrev SourcePath := List String

inductive AbsenceReason where
  | sourceFieldMissing
  | statusMetadataMissing
  deriving DecidableEq, Repr

/-- `:variant :observed`, or the fields retained on an absent status map. -/
inductive ChannelStatus where
  | observed
  | absent (reason : AbsenceReason)
      (paths : Option (List SourcePath))
      (coercedTo : Option ℚ)
  deriving DecidableEq, Repr

structure TaggedValue where
  status : ChannelStatus
  value : EdnValue
  deriving DecidableEq, Repr

structure ObservationEnvelope where
  typeTag : String
  channels : Channel → TaggedValue

/-- `futon2.aif.observation/observation-envelope`: a missing map value gets
numeric zero; missing status metadata gets the explicit metadata-missing tag;
observed and absent statuses otherwise retain their variant. -/
def observationEnvelope
    (observation : Channel → Option EdnValue)
    (statusMetadata : Channel → Option ChannelStatus) : ObservationEnvelope :=
  { typeTag := "futon2.aif/tagged-observation"
    channels := fun c =>
      { status := (statusMetadata c).getD
          (.absent .statusMetadataMissing none none)
        value := (observation c).getD (.number 0) } }

theorem observationEnvelope_value
    (observation : Channel → Option EdnValue)
    (statusMetadata : Channel → Option ChannelStatus) (c : Channel) :
    ((observationEnvelope observation statusMetadata).channels c).value =
      (observation c).getD (.number 0) := rfl

theorem observationEnvelope_status_observed_iff
    (observation : Channel → Option EdnValue)
    (statusMetadata : Channel → Option ChannelStatus) (c : Channel) :
    ((observationEnvelope observation statusMetadata).channels c).status = .observed ↔
      statusMetadata c = some .observed := by
  cases h : statusMetadata c with
  | none => simp [observationEnvelope, h]
  | some status =>
      cases status <;> simp [observationEnvelope, h]

theorem observationEnvelope_present_null
    (observation : Channel → Option EdnValue)
    (statusMetadata : Channel → Option ChannelStatus) (c : Channel)
    (h : observation c = some .null) :
    ((observationEnvelope observation statusMetadata).channels c).value = .null := by
  simp [observationEnvelope, h]

private def allPresentObservation : Channel → Option EdnValue
  | .loopHealth => some (.number (1 / 10))
  | .supportCoverage => some (.number (1 / 5))
  | .attackCoverage => some (.number (3 / 10))
  | .missionHealth => some (.number (2 / 5))
  | .stackPct => some (.number (1 / 2))
  | .consultingPct => some (.number (3 / 5))
  | .portfolioPct => some (.number (7 / 10))
  | .mathematicsPct => some (.number (4 / 5))
  | .activeRepoRatio => some (.number (1 / 2))
  | .sorryCountNorm => some (.number (3 / 10))
  | .couplingDensity => some (.number (1 / 3))
  | .ticksFiringRatio => some (.number (1 / 2))
  | .depositingSignal => some (.number (9 / 10))
  | .annotationHealth => some (.number 1)

private def allObserved : Channel → Option ChannelStatus := fun _ => some .observed

/-- Clojure:
```
(observation-envelope
  (observe
    {:loop-health {:overall 0.1}
     :support-attack {:support-coverage 0.2 :attack-coverage 0.3}
     :mission-triage {:health 0.4}
     :graph {:dynamics {:commit-percentages
                        {:stack 0.5 :consulting 0.6 :portfolio 0.7 :mathematics 0.8}
                        :ticks [:a :b :c :d]}
             :summary {:active-repos 2 :total-repos 4 :total-sorrys 3
                       :coupling-edges 2 :ticks-firing 2}}
     :frames {:depositing-signal 0.9}
     :annotation-graph {:health 1.0}}))
```
-/
theorem allPresentNumeric :
    (observationEnvelope allPresentObservation allObserved).typeTag =
      "futon2.aif/tagged-observation" ∧
    Channel.all.map (observationEnvelope allPresentObservation allObserved).channels =
      [ ⟨.observed, .number (1 / 10)⟩
      , ⟨.observed, .number (1 / 5)⟩
      , ⟨.observed, .number (3 / 10)⟩
      , ⟨.observed, .number (2 / 5)⟩
      , ⟨.observed, .number (1 / 2)⟩
      , ⟨.observed, .number (3 / 5)⟩
      , ⟨.observed, .number (7 / 10)⟩
      , ⟨.observed, .number (4 / 5)⟩
      , ⟨.observed, .number (1 / 2)⟩
      , ⟨.observed, .number (3 / 10)⟩
      , ⟨.observed, .number (1 / 3)⟩
      , ⟨.observed, .number (1 / 2)⟩
      , ⟨.observed, .number (9 / 10)⟩
      , ⟨.observed, .number 1⟩ ] := by
  norm_num [observationEnvelope, allPresentObservation, allObserved, Channel.all]

private def loopHealthPath : SourcePath := ["loop-health", "overall"]

/-- Clojure:
`(observation-envelope (observe {:loop-health {}}))`. -/
theorem sourceFieldAbsent :
    (observationEnvelope
      (fun _ => none)
      (fun c => if c = .loopHealth then
        some (.absent .sourceFieldMissing (some [loopHealthPath]) (some 0))
        else none)).channels .loopHealth =
      ⟨.absent .sourceFieldMissing (some [loopHealthPath]) (some 0), .number 0⟩ := by
  decide

/-- Clojure:
`(observation-envelope (observe {:loop-health {:overall "bad"}}))`. -/
theorem observedNonNumeric :
    (observationEnvelope
      (fun c => if c = .loopHealth then some (.text "bad") else none)
      (fun c => if c = .loopHealth then some .observed else none)).channels .loopHealth =
      ⟨.observed, .text "bad"⟩ := by
  decide

/-- Clojure:
`(observation-envelope (observe {:loop-health {:overall 1.5}}))`. -/
theorem observedOutOfRange :
    (observationEnvelope
      (fun c => if c = .loopHealth then some (.number (3 / 2)) else none)
      (fun c => if c = .loopHealth then some .observed else none)).channels .loopHealth =
      ⟨.observed, .number (3 / 2)⟩ := by
  norm_num [observationEnvelope]

/-- Clojure: `(observation-envelope {:loop-health 0.7})`. -/
theorem statusMetadataMissing :
    let envelope := observationEnvelope
      (fun c => if c = .loopHealth then some (.number (7 / 10)) else none)
      (fun _ => none)
    envelope.channels .loopHealth =
        ⟨.absent .statusMetadataMissing none none, .number (7 / 10)⟩ ∧
      envelope.channels .missionHealth =
        ⟨.absent .statusMetadataMissing none none, .number 0⟩ := by
  have h : Channel.missionHealth ≠ Channel.loopHealth := by decide
  norm_num [observationEnvelope, h]

/-- Clojure:
`(observation-envelope (with-meta {:loop-health nil}
  {:futon2.aif.observation/channel-statuses
   {:loop-health {:variant :absent :reason :status-metadata-missing}}}))`. -/
theorem explicitNullIsNotDefaulted :
    (observationEnvelope
      (fun c => if c = .loopHealth then some .null else none)
      (fun c => if c = .loopHealth then
        some (.absent .statusMetadataMissing none none) else none)).channels .loopHealth =
      ⟨.absent .statusMetadataMissing none none, .null⟩ := by
  decide

/-- Clojure: `(observation-envelope {})`. -/
theorem missingValueDefaultsZero :
    (observationEnvelope (fun _ => none) (fun _ => none)).channels .missionHealth =
      ⟨.absent .statusMetadataMissing none none, .number 0⟩ := rfl

/-- Clojure:
`(observation-envelope
  (observe {:loop-health {:overall nil}}))`. -/
theorem explicitNilSourceFieldAbsent :
    (observationEnvelope
      (fun c => if c = .loopHealth then some .null else none)
      (fun c => if c = .loopHealth then
        some (.absent .sourceFieldMissing (some [loopHealthPath]) (some 0))
        else none)).channels .loopHealth =
      ⟨.absent .sourceFieldMissing (some [loopHealthPath]) (some 0), .null⟩ := by
  decide

end DarkTower.WarMachine.EngineeringObservationEnvelope
