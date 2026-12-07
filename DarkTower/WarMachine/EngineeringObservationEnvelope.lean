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

Requirement R2 asks for a normalised observation vector. The envelope is where
that is enforced: a channel whose source value was read (`:variant :observed`)
keeps its value only when the value is a finite number in `[0, 1]`; otherwise
the entry is tagged `:invalid` with a reason and carries no value. A channel
whose source field was absent carries the value its status says it was coerced
to. This file states only the pure envelope boundary: it does not state
`observe`, `sense->vector`, or any other observation grain.
-/

namespace DarkTower.WarMachine.EngineeringObservationEnvelope

open DarkTower.WarMachine.Holes

/-- The value kinds exercised at the envelope boundary. Numbers are rational
so the branch fixtures are closed computations; `nonFinite` stands for the
doubles NaN, `##Inf` and `##-Inf`, which have no rational value. -/
inductive EdnValue where
  | number (value : ℚ)
  | nonFinite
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

/-- The status `observe` attaches to a channel: `:variant :observed`, or the
fields retained on an absent status map. -/
inductive SourceStatus where
  | observed
  | absent (reason : AbsenceReason)
      (paths : Option (List SourcePath))
      (coercedTo : Option ℚ)
  deriving DecidableEq, Repr

inductive InvalidReason where
  | notANumber
  | notFinite
  | outOfRange
  deriving DecidableEq, Repr

/-- The status on an envelope entry. `invalid` keeps the refused value; the
Clojure keeps its printed form under `:raw`. -/
inductive ChannelStatus where
  | observed
  | absent (reason : AbsenceReason)
      (paths : Option (List SourcePath))
      (coercedTo : Option ℚ)
  | invalid (reason : InvalidReason) (raw : EdnValue)
  deriving DecidableEq, Repr

/-- An envelope entry. `value = none` is an entry with no `:value` key. -/
structure TaggedValue where
  status : ChannelStatus
  value : Option EdnValue
  deriving DecidableEq, Repr

structure ObservationEnvelope where
  typeTag : String
  channels : Channel → TaggedValue

/-- Why a value read from a source is not a channel reading, or `none` when it
is a finite number in `[0, 1]` (`invalid-observed-reason`). -/
def invalidReason : EdnValue → Option InvalidReason
  | .number q => if q < 0 ∨ 1 < q then some .outOfRange else none
  | .nonFinite => some .notFinite
  | _ => some .notANumber

/-- One envelope entry from a channel's value and status. -/
def taggedValue (value : EdnValue) : SourceStatus → TaggedValue
  | .observed =>
      match invalidReason value with
      | some reason => ⟨.invalid reason value, none⟩
      | none => ⟨.observed, some value⟩
  | .absent reason paths (some q) => ⟨.absent reason paths (some q), some (.number q)⟩
  | .absent reason paths none => ⟨.absent reason paths none, some value⟩

/-- `futon2.aif.observation/observation-envelope`: a missing map value is
numeric zero; missing status metadata is the explicit metadata-missing tag; an
observed value is kept only when it is a finite number in `[0, 1]`; an absent
channel with a coerced-to value carries that value. -/
def observationEnvelope
    (observation : Channel → Option EdnValue)
    (statusMetadata : Channel → Option SourceStatus) : ObservationEnvelope :=
  { typeTag := "futon2.aif/tagged-observation"
    channels := fun c =>
      taggedValue ((observation c).getD (.number 0))
        ((statusMetadata c).getD (.absent .statusMetadataMissing none none)) }

/-- R2's range: an entry tagged observed carries a rational in `[0, 1]`. -/
theorem taggedValue_observed_in_unit_interval (value : EdnValue) (status : SourceStatus)
    (h : (taggedValue value status).status = .observed) :
    ∃ q : ℚ, (taggedValue value status).value = some (.number q) ∧ 0 ≤ q ∧ q ≤ 1 := by
  cases status with
  | absent reason paths coercedTo => cases coercedTo <;> simp [taggedValue] at h
  | observed =>
      cases value with
      | number q =>
          by_cases hq : q < 0 ∨ 1 < q
          · simp [taggedValue, invalidReason, hq] at h
          · refine ⟨q, by simp [taggedValue, invalidReason, hq], ?_, ?_⟩
            · exact not_lt.mp (fun hlt => hq (Or.inl hlt))
            · exact not_lt.mp (fun hlt => hq (Or.inr hlt))
      | nonFinite => simp [taggedValue, invalidReason] at h
      | text s => simp [taggedValue, invalidReason] at h
      | keyword s => simp [taggedValue, invalidReason] at h
      | boolean b => simp [taggedValue, invalidReason] at h
      | null => simp [taggedValue, invalidReason] at h

theorem observationEnvelope_observed_in_unit_interval
    (observation : Channel → Option EdnValue)
    (statusMetadata : Channel → Option SourceStatus) (c : Channel)
    (h : ((observationEnvelope observation statusMetadata).channels c).status = .observed) :
    ∃ q : ℚ, ((observationEnvelope observation statusMetadata).channels c).value =
      some (.number q) ∧ 0 ≤ q ∧ q ≤ 1 :=
  taggedValue_observed_in_unit_interval _ _ h

/-- An invalid entry has no value. -/
theorem taggedValue_invalid_has_no_value (value : EdnValue) (status : SourceStatus)
    (reason : InvalidReason) (raw : EdnValue)
    (h : (taggedValue value status).status = .invalid reason raw) :
    (taggedValue value status).value = none := by
  cases status with
  | absent r paths coercedTo => cases coercedTo <;> simp [taggedValue] at h
  | observed =>
      cases hr : invalidReason value with
      | none => simp [taggedValue, hr] at h
      | some r => simp [taggedValue, hr]

/-- An absent channel with a coerced-to value carries that value, whatever the
map held: an explicit nil and a missing key give the same entry. -/
theorem taggedValue_absent_coerced (value : EdnValue) (reason : AbsenceReason)
    (paths : Option (List SourcePath)) (q : ℚ) :
    taggedValue value (.absent reason paths (some q)) =
      ⟨.absent reason paths (some q), some (.number q)⟩ := rfl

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

private def allObserved : Channel → Option SourceStatus := fun _ => some .observed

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
      [ ⟨.observed, some (.number (1 / 10))⟩
      , ⟨.observed, some (.number (1 / 5))⟩
      , ⟨.observed, some (.number (3 / 10))⟩
      , ⟨.observed, some (.number (2 / 5))⟩
      , ⟨.observed, some (.number (1 / 2))⟩
      , ⟨.observed, some (.number (3 / 5))⟩
      , ⟨.observed, some (.number (7 / 10))⟩
      , ⟨.observed, some (.number (4 / 5))⟩
      , ⟨.observed, some (.number (1 / 2))⟩
      , ⟨.observed, some (.number (3 / 10))⟩
      , ⟨.observed, some (.number (1 / 3))⟩
      , ⟨.observed, some (.number (1 / 2))⟩
      , ⟨.observed, some (.number (9 / 10))⟩
      , ⟨.observed, some (.number 1)⟩ ] := by
  norm_num [observationEnvelope, taggedValue, invalidReason, allPresentObservation, allObserved,
    Channel.all]

private def loopHealthPath : SourcePath := ["loop-health", "overall"]

/-- Clojure:
`(observation-envelope (observe {:loop-health {}}))`. -/
theorem sourceFieldAbsent :
    (observationEnvelope
      (fun _ => none)
      (fun c => if c = .loopHealth then
        some (.absent .sourceFieldMissing (some [loopHealthPath]) (some 0))
        else none)).channels .loopHealth =
      ⟨.absent .sourceFieldMissing (some [loopHealthPath]) (some 0), some (.number 0)⟩ := by
  simp [observationEnvelope, taggedValue]

/-- Clojure:
`(observation-envelope (observe {:loop-health {:overall "bad"}}))`. -/
theorem observedNonNumeric :
    (observationEnvelope
      (fun c => if c = .loopHealth then some (.text "bad") else none)
      (fun c => if c = .loopHealth then some .observed else none)).channels .loopHealth =
      ⟨.invalid .notANumber (.text "bad"), none⟩ := by
  simp [observationEnvelope, taggedValue, invalidReason]

/-- Clojure:
`(observation-envelope (observe {:loop-health {:overall 1.5}}))`. -/
theorem observedOutOfRange :
    (observationEnvelope
      (fun c => if c = .loopHealth then some (.number (3 / 2)) else none)
      (fun c => if c = .loopHealth then some .observed else none)).channels .loopHealth =
      ⟨.invalid .outOfRange (.number (3 / 2)), none⟩ := by
  norm_num [observationEnvelope, taggedValue, invalidReason]

/-- Clojure:
`(observation-envelope (observe {:loop-health {:overall ##NaN}}))`. -/
theorem observedNonFinite :
    (observationEnvelope
      (fun c => if c = .loopHealth then some .nonFinite else none)
      (fun c => if c = .loopHealth then some .observed else none)).channels .loopHealth =
      ⟨.invalid .notFinite .nonFinite, none⟩ := by
  simp [observationEnvelope, taggedValue, invalidReason]

/-- Clojure: `(observation-envelope (observe {:loop-health {:overall 1}}))` and
the same with `0`: the ends of the range are valid readings. -/
theorem observedRangeEnds :
    taggedValue (.number 1) .observed = ⟨.observed, some (.number 1)⟩ ∧
    taggedValue (.number 0) .observed = ⟨.observed, some (.number 0)⟩ := by
  norm_num [taggedValue, invalidReason]

/-- Clojure: `(observation-envelope {:loop-health 0.7})`. -/
theorem statusMetadataMissing :
    let envelope := observationEnvelope
      (fun c => if c = .loopHealth then some (.number (7 / 10)) else none)
      (fun _ => none)
    envelope.channels .loopHealth =
        ⟨.absent .statusMetadataMissing none none, some (.number (7 / 10))⟩ ∧
      envelope.channels .missionHealth =
        ⟨.absent .statusMetadataMissing none none, some (.number 0)⟩ := by
  have h : Channel.missionHealth ≠ Channel.loopHealth := by decide
  norm_num [observationEnvelope, taggedValue, h]

/-- Clojure:
`(observation-envelope (with-meta {:loop-health nil}
  {:futon2.aif.observation/channel-statuses
   {:loop-health {:variant :absent :reason :status-metadata-missing}}}))`. -/
theorem explicitNullWithoutCoercionIsKept :
    (observationEnvelope
      (fun c => if c = .loopHealth then some .null else none)
      (fun c => if c = .loopHealth then
        some (.absent .statusMetadataMissing none none) else none)).channels .loopHealth =
      ⟨.absent .statusMetadataMissing none none, some .null⟩ := by
  simp [observationEnvelope, taggedValue]

/-- Clojure: `(observation-envelope {})`. -/
theorem missingValueDefaultsZero :
    (observationEnvelope (fun _ => none) (fun _ => none)).channels .missionHealth =
      ⟨.absent .statusMetadataMissing none none, some (.number 0)⟩ := rfl

/-- Clojure:
`(observation-envelope
  (observe {:loop-health {:overall nil}}))`. -/
theorem explicitNilSourceFieldAbsent :
    (observationEnvelope
      (fun c => if c = .loopHealth then some .null else none)
      (fun c => if c = .loopHealth then
        some (.absent .sourceFieldMissing (some [loopHealthPath]) (some 0))
        else none)).channels .loopHealth =
      ⟨.absent .sourceFieldMissing (some [loopHealthPath]) (some 0), some (.number 0)⟩ := by
  simp [observationEnvelope, taggedValue]

end DarkTower.WarMachine.EngineeringObservationEnvelope
