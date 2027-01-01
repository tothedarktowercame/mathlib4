import DarkTower.WarMachine.LifecycleTurn

/-!
One plan step sends a forecast to one piece of work. The work returns five
separate readings. The forecast in the example is supplied and provisional.
Using one click as the first stretch that learning looks back over is a
candidate answer, not yet Joe's. This file gives no credit across clicks
and is not read by any choice.
-/

namespace DarkTower.WarMachine.PlanWorkExchange

open DarkTower.AIF
open LifecycleTurn (ClaimTruth ObservationValue Instrument CostBucket instrumentLikelihood)
open scoped BigOperators

structure PatternVersion where
  name : String
  version : String
  deriving DecidableEq

structure RowVersion where
  mission : String
  row : String
  statement : String
  pattern : PatternVersion
  deriving DecidableEq

structure Step where
  target : RowVersion
  attempt : String
  deriving DecidableEq

structure Forecast where
  step : Step
  chance : ℚ
  /-- Where the supplied number came from. -/
  source : String
  savedAt : Nat
  used : List String
  deriving DecidableEq

structure Evidence where
  id : String
  target : RowVersion
  savedAt : Nat
  observed : ObservationValue
  deriving DecidableEq

def remaining (f : Forecast) (es : List Evidence) : List Evidence :=
  es.filter fun e => !f.used.contains e.id

def binary (p : ℝ) : ClaimTruth → ℝ
  | .holds => p
  | .fails => 1 - p

/-- The library's update on a certain reading, with no transition of the claim. -/
noncomputable def read (i : Instrument) (e : Evidence) (p : ClaimTruth → ℝ) :=
  softUpdate (instrumentLikelihood i) (fun v => if v = e.observed then 1 else 0) p

noncomputable def start (i : Instrument) (f : Forecast) (es : List Evidence) :
    Option (ClaimTruth → ℝ) :=
  (remaining f es).foldl (fun p e => p.bind (read i e)) (some (binary f.chance))

theorem fresh (i : Instrument) (f : Forecast) :
    start i f [] = some (binary f.chance) := rfl

theorem unused (i : Instrument) (f : Forecast) (e : Evidence)
    (h : e.id ∉ f.used) : start i f [e] = read i e (binary f.chance) := by
  simp [start, remaining, h]

theorem alreadyUsed (i : Instrument) (f : Forecast) (e : Evidence) (es : List Evidence)
    (h : e.id ∈ f.used) : start i f (e :: es) = start i f es := by
  simp [start, remaining, h]

inductive Reading (α : Type) where
  | read (value : α)
  | missing
  | refused (reason : String)
  deriving DecidableEq

inductive Result where
  | attempted (verdict : ObservationValue)
  | returned (reason : String)
  deriving DecidableEq

structure Audit where
  receipt : String
  agrees : Bool
  deriving DecidableEq

structure Learning where
  receipt : String
  about : String
  before : ℚ
  after : ℚ
  deriving DecidableEq

structure Readings where
  result : Reading Result
  cost : Reading CostBucket
  method : Reading PatternVersion
  bookkeeping : Reading Audit
  learned : Reading Learning
  deriving DecidableEq

/-- What the run reader obtains from the actual attempt and its receipts.
    The forecast and the claimed return record are separate inputs. -/
inductive Actual where
  | attempted (step : Step) (atIndex : Nat) (opening : ℚ)
      (verdict : Reading ObservationValue) (cost : Reading CostBucket)
      (method : Reading PatternVersion) (bookkeeping : Reading Audit) (learned : Reading Learning)
  | returned (step : Step) (atIndex : Nat) (reason : String)
      (cost : Reading CostBucket) (bookkeeping : Reading Audit)

def Actual.step : Actual → Step
  | .attempted s .. | .returned s .. => s

def Actual.atIndex : Actual → Nat
  | .attempted _ t .. | .returned _ t .. => t

def Actual.readings : Actual → Readings
  | .attempted _ _ _ v c m b l =>
    ⟨(match v with
      | .read o => .read (.attempted o)
      | .missing => .missing
      | .refused why => .refused why), c, m, b, l⟩
  | .returned _ _ why c b => ⟨.read (.returned why), c, .missing, b, .missing⟩

structure Settings where
  expected : Forecast
  instrument : Instrument
  saved : List Evidence
  learnedBefore : List String

structure Exchange where
  down : Forecast
  up : Readings

def methodMatches (wanted : PatternVersion) : Reading PatternVersion → Bool
  | .read p => decide (p = wanted)
  | _ => true

def learningFresh (seen : List String) : Reading Learning → Bool
  | .read l => !seen.contains l.receipt
  | _ => true

/-- Compare with independent inputs. Evidence may have been saved after the
forecast but before the work. Evidence listed as used must predate the forecast. -/
def recordsAgree (s : Settings) (a : Actual) (x : Exchange) : Prop :=
  x.down = s.expected ∧ x.down.step = a.step ∧ x.down.savedAt < a.atIndex ∧
  0 ≤ x.down.chance ∧ x.down.chance ≤ 1 ∧
  (s.saved.map Evidence.id).Nodup ∧ x.down.used.Nodup ∧
  s.saved.all (fun e => e.target == a.step.target &&
    decide (e.savedAt < a.atIndex)) = true ∧
  x.down.used.all (fun id => s.saved.any fun e => e.id == id &&
    decide (e.savedAt ≤ x.down.savedAt)) = true ∧
  x.up = a.readings ∧
  methodMatches a.step.target.pattern x.up.method = true ∧
  learningFresh s.learnedBefore x.up.learned = true

instance (s : Settings) (a : Actual) (x : Exchange) : Decidable (recordsAgree s a x) := by
  unfold recordsAgree
  infer_instance

def checkReadings (s : Settings) (a : Actual) (x : Exchange) : Bool :=
  decide (recordsAgree s a x)

def openingAgrees (s : Settings) (a : Actual) : Prop :=
  match a with
  | .attempted _ _ opening .. =>
    (start s.instrument s.expected s.saved).map (fun p => p .holds) = some (opening : ℝ)
  | .returned .. => True

/-- The exact check also compares the computed opening belief to the one
that the attempt used. -/
def Valid (s : Settings) (a : Actual) (x : Exchange) : Prop :=
  recordsAgree s a x ∧ openingAgrees s a

noncomputable def check (s : Settings) (a : Actual) (x : Exchange) : Bool :=
  @decide (Valid s a x) (Classical.propDecidable _)

theorem checkExact (s : Settings) (a : Actual) (x : Exchange) :
    check s a x = true ↔ Valid s a x := by
  classical
  unfold check
  exact decide_eq_true_iff

theorem oneAttempt (s : Settings) (a : Actual) (x : Exchange) (h : Valid s a x) :
    x.down.step = s.expected.step ∧ x.down.step = a.step ∧ x.up = a.readings := by
  obtain ⟨intended, sameStep, _, _, _, _, _, _, _, actual, _, _⟩ := h.1
  exact ⟨congrArg Forecast.step intended, sameStep, actual⟩

theorem noAttempt (s : Settings) (x : Exchange) (k : Step) (t : Nat)
    (why : String) (c : Reading CostBucket) (b : Reading Audit)
    (h : Valid s (.returned k t why c b) x) :
    x.up.result = .read (.returned why) :=
  congrArg Readings.result (oneAttempt s _ x h).2.2

theorem noRepeatedLearning (s : Settings) (a : Actual) (x : Exchange)
    (l : Learning) (h : Valid s a x) (hl : x.up.learned = .read l) :
    l.receipt ∉ s.learnedBefore := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, freshReceipt⟩ := h.1
  simpa [hl, learningFresh] using freshReceipt

/-- Advance the receipt list after acceptance. The caller retains the list. -/
def rememberLearning (s : Settings) (x : Exchange) : Settings :=
  match x.up.learned with
  | .read l => {s with learnedBefore := l.receipt :: s.learnedBefore}
  | _ => s

theorem noReplay (s : Settings) (a : Actual) (x : Exchange)
    (l : Learning) (hl : x.up.learned = .read l) :
    ¬ Valid (rememberLearning s x) a x := by
  intro h
  have freshReceipt := noRepeatedLearning _ _ _ l h hl
  exact freshReceipt (by simp [rememberLearning, hl])

def earnsCredit (r : Readings) : Bool :=
  r.result == .read (.attempted .passingWitness)

theorem learnedFailure (r : Readings)
    (h : r.result = .read (.attempted .recordedMismatch)) :
    earnsCredit r = false := by rw [earnsCredit, h]; decide

namespace Example

def target : RowVersion :=
  ⟨"map then derive", "derive", "derive-v1", ⟨"reuse mapping", "v1"⟩⟩

def step : Step := ⟨target, "derive-1"⟩

def forecast : Forecast := ⟨step, 2/3, "supplied provisional forecast", 1, []⟩

def mapped : Evidence := ⟨"map-checked", target, 1, .passingWitness⟩

def ratioTwo : Instrument :=
  LifecycleTurn.Examples.instrument (2/3) (by norm_num) (by norm_num)

-- This is the reliability in LifecycleFirstStep.Defaults.provisional.
def clickInstrument : Instrument :=
  LifecycleTurn.Examples.instrument (9/10) (by norm_num) (by norm_num)

noncomputable def opening (i : Instrument) (f : Forecast) (es : List Evidence) :=
  (start i f es).map fun p => p .holds

private theorem states : (Finset.univ : Finset ClaimTruth) = {.holds, .fails} := by decide

private theorem point (i : Instrument) (e : Evidence) (p q : ℝ)
    (h : instrumentLikelihood i .holds e.observed * p +
      instrumentLikelihood i .fails e.observed * (1 - p) ≠ 0)
    (hq : instrumentLikelihood i .holds e.observed * p /
      (instrumentLikelihood i .holds e.observed * p +
        instrumentLikelihood i .fails e.observed * (1 - p)) = q) :
    (read i e (binary p)).map (fun b => b .holds) = some q := by
  simp [read, softUpdate, softEvidence, softLikelihood_point, states, binary, h, hq]

theorem ratioExample : opening ratioTwo forecast [mapped] = some (4/5) := by
  rw [opening, unused _ _ _ (by decide)]
  apply point <;>
    norm_num [forecast, mapped, ratioTwo, LifecycleTurn.Examples.instrument, instrumentLikelihood]

theorem reusedExample :
    opening ratioTwo {forecast with used := [mapped.id]} [mapped] = some (2/3) := by
  rw [opening, alreadyUsed _ _ _ _ (by decide), fresh]
  norm_num [binary, forecast]

theorem clickExample : opening clickInstrument forecast [mapped] = some (18/19) := by
  rw [opening, unused _ _ _ (by decide)]
  apply point <;>
    norm_num [forecast, mapped, clickInstrument, LifecycleTurn.Examples.instrument, instrumentLikelihood]

def mismatch : Evidence := {mapped with id := "earlier-mismatch", observed := .recordedMismatch}

theorem clickMismatch : opening clickInstrument forecast [mismatch] = some (2/11) := by
  rw [opening, unused _ _ _ (by decide)]
  apply point <;>
    norm_num [forecast, mismatch, mapped, clickInstrument, LifecycleTurn.Examples.instrument,
      instrumentLikelihood]

def settings : Settings := ⟨forecast, ratioTwo, [mapped], []⟩

def passed : Actual :=
  .attempted step 2 (4/5) (.read .passingWitness) (.read .low) (.read target.pattern)
    (.read ⟨"pass-check", true⟩) .missing

def returned : Actual :=
  .returned step 2 "premise open" .missing (.read ⟨"return-check", true⟩)

def failed : Actual :=
  .attempted step 2 (4/5) (.read .recordedMismatch) (.read .high) (.read target.pattern)
    (.read ⟨"failure-check", true⟩) (.read ⟨"cost-1", "high attempt count", 5/42, 47/42⟩)

def record (a : Actual) : Exchange := ⟨forecast, a.readings⟩

theorem passChecks : Valid settings passed (record passed) := by
  refine ⟨by decide +kernel, ?_⟩
  change opening ratioTwo forecast [mapped] = some ((4/5 : ℚ) : ℝ)
  simpa using ratioExample

theorem returnChecks : Valid settings returned (record returned) := ⟨by decide +kernel, trivial⟩

theorem failureChecks : Valid settings failed (record failed) ∧
    (record failed).up.learned = .read ⟨"cost-1", "high attempt count", 5/42, 47/42⟩ ∧
    earnsCredit (record failed).up = false := by
  refine ⟨⟨by decide +kernel, ?_⟩, rfl, by decide⟩
  change opening ratioTwo forecast [mapped] = some ((4/5 : ℚ) : ℝ)
  simpa using ratioExample

def newerStatement : Exchange :=
  { record passed with down := {forecast with step := {step with
    target := {target with statement := "derive-v2"}}} }

def newerPattern : Exchange :=
  { record passed with down := {forecast with step := {step with
    target := {target with pattern := {target.pattern with version := "v2"}}}} }

theorem anotherStatement : ¬ Valid settings passed newerStatement :=
  fun h => (by decide : newerStatement.down ≠ settings.expected) h.1.1

theorem anotherPattern : ¬ Valid settings passed newerPattern :=
  fun h => (by decide : newerPattern.down ≠ settings.expected) h.1.1

def predictedPass : Exchange :=
  { record failed with up := {failed.readings with result := .read (.attempted .passingWitness)} }

theorem forecastIsNotResult : ¬ Valid settings failed predictedPass := fun h =>
  (by decide : predictedPass.up ≠ failed.readings) (oneAttempt settings _ _ h).2.2

theorem resultWithoutAttempt :
    ¬ Valid settings returned {record returned with up := (record passed).up} := fun h =>
  (by decide : (record passed).up.result ≠ .read (.returned "premise open"))
    (noAttempt settings _ _ _ _ _ _ h)

def wrongOpening : Actual :=
  .attempted step 2 (1/2) (.read .passingWitness) (.read .low) (.read target.pattern)
    (.read ⟨"pass-check", true⟩) .missing

theorem wrongOpeningRefused : ¬ Valid settings wrongOpening (record wrongOpening) := by
  intro h
  have mismatch : opening ratioTwo forecast [mapped] = some ((1/2 : ℚ) : ℝ) := h.2
  rw [ratioExample] at mismatch
  norm_num at mismatch

theorem duplicateEvidenceRefused :
    ¬ Valid {settings with saved := [mapped, mapped]} passed (record passed) := by
  intro h
  obtain ⟨_, _, _, _, _, unique, _, _, _, _, _, _⟩ := h.1
  exact (by decide : ¬ ([mapped, mapped].map Evidence.id).Nodup) unique

theorem repeatedReceipt :
    ¬ Valid (rememberLearning settings (record failed)) failed (record failed) :=
  noReplay _ _ _ _ rfl

end Example
end DarkTower.WarMachine.PlanWorkExchange
