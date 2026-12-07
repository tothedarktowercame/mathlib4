import DarkTower.AIF.TermsMachine
import DarkTower.AIF.TermsRemaining
import DarkTower.AIF.ModelRelations
import DarkTower.WarMachine.SensoryPredictionError

/-!
# Prediction-error and adjudication-rate relations

Buckley et al. 2017 give the sensory error in equation 46
(`refs/buckley2017.txt:1128-1134`):

> where we have again used the auxiliary variables
> εα
> zrns   ”   ϕαrns ´ gαrns                       (46)
> εα
> wrns   ”   µαrn`1s ´ fαrns .                   (47)

Thus the sensory sign is observation minus the generative prediction.

For adjudication rates, the census header cites Da Costa et al. 2020's
likelihood entry (`refs/dacosta2020.txt:315-318`):

> A               Likelihood matrix. The probability of the               Random variable over the subset of
> state-outcome pair oτ , sτ is given by oτ · Asτ .             Mn×m (R) with Pcolumns in
> {x ∈ Rk |xi > 0, i xi = 1}.

The counted false-positive/false-negative parameterisation is explicitly the
machine's binary likelihood construction, not a second quantity in that
paper. `AdjudicationCounts` cites `observation_rates.clj:32-48,75-107,156-216`
for raw paired-record counts. `ChannelIdentity` cites the stack's C6 identity
filter and makes no literature claim. `Revision3Rates` cites
`scan_learn.clj`'s current-identity filtering and an explicitly authorised
Jeffreys prior; it is a smoothed successor, not the raw census rate.
-/

namespace DarkTower.AIF.PredictionErrorRatesRelations

open DarkTower.AIF
open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.MachinePredictionError
open DarkTower.WarMachine.Proof2

noncomputable section

/-! ## Sensory prediction error -/

/-- The registry `Holes.predictionError` is exactly the census equation when
the census observation map is the identity on channel means. Both use the sign
observation minus prediction. -/
theorem holes_predictionError_eq_census (o : ObservationVector)
    (mean : Channel → ℝ) :
    Holes.predictionError o mean =
      AIF.sensoryPredictionError (fun (m : Channel → ℝ) k => m k) o mean := by
  funext k
  rfl

/-- On the machine's present branch, its raw `error` field is census ε; its
`perCallPrecision` and `weightedError` are extra quantities not carried by the
census entry. -/
theorem machine_present_error_eq_census (minVariance ob predictedMean variance : ℝ)
    (k : Channel) :
    let o : ObservationVector := ⟨fun _ => ob⟩
    let g : Unit → Channel → ℝ := fun _ _ => predictedMean
    machineChannelPredictionError minVariance (Field.value ob)
        ⟨Field.value predictedMean, Field.value variance⟩ =
      Outcome.present
        { observed := ob
          predictedMean := predictedMean
          predictedVariance := variance
          error := AIF.sensoryPredictionError g o () k
          perCallPrecision := 1 / max variance minVariance
          weightedError :=
            AIF.sensoryPredictionError g o () k * (1 / max variance minVariance) } := by
  rfl

/-- Exact instance: ε = 3-1 = 2, the clamped variance is 1/4, per-call
precision is 4, and the machine's weighted error is 8. -/
theorem machine_present_exact_instance (k : Channel) :
    let r := presentRecord (1 / 100) 3 1 (1 / 4)
    let o : ObservationVector := ⟨fun _ => 3⟩
    r.error = AIF.sensoryPredictionError (fun (_ : Unit) _ => 1) o () k ∧
      r.perCallPrecision = 4 ∧ r.weightedError = 8 := by
  norm_num [presentRecord, AIF.sensoryPredictionError,
    SensoryPredictionError.sensoryPredictionError]

/-- The census equation remains defined when variance is absent, while the
machine refuses: the machine definition is only related on its present branch. -/
theorem missing_variance_separates_machine_from_census (k : Channel) :
    (∃ offending, machineChannelPredictionError (1 / 100) (Field.value 3)
        ⟨Field.value 1, Field.missing⟩ = Outcome.refused offending) ∧
      AIF.sensoryPredictionError (fun (_ : Unit) _ => 1)
        (⟨fun _ => 3⟩ : ObservationVector) () k = 2 := by
  constructor
  · exact ⟨offences (Field.value 3) ⟨Field.value 1, Field.missing⟩, rfl⟩
  · norm_num [AIF.sensoryPredictionError,
      SensoryPredictionError.sensoryPredictionError]

/-! ## Population, raw adjudication rates, and Revision-3 rates -/

def currentMechanism : ChannelIdentity.Mechanism :=
  { name := "check", source := "current" }

/-- Five present and five absent references, all reported correctly. -/
def tenCorrectRecords : List (AdjudicationCounts.Record Unit Unit) :=
  (List.range 10).map fun i =>
    { tokenClass := ()
      subject := ()
      recorded := some (decide (i < 5))
      admitted := some (if i < 5 then .present else .absent) }

def tenCurrentLabels : List (ChannelIdentity.Label Unit Unit) :=
  tenCorrectRecords.map fun r => ⟨r, some currentMechanism⟩

theorem tenCorrect_fullyMeasured :
    AdjudicationCounts.FullyMeasured tenCorrectRecords (fun _ : Unit => ()) := by
  intro v
  cases v
  decide

theorem tenCorrect_falseNeg_cell :
    AdjudicationCounts.cellOf () .falseNeg tenCorrectRecords = .observed 0 5 := by
  decide

theorem tenCorrect_falsePos_cell :
    AdjudicationCounts.cellOf () .falsePos tenCorrectRecords = .observed 0 5 := by
  decide

theorem tenCorrect_falseNeg_denominator :
    Revision3Rates.denominator () .falseNeg tenCorrectRecords = 5 := by
  decide

theorem tenCorrect_falsePos_denominator :
    Revision3Rates.denominator () .falsePos tenCorrectRecords = 5 := by
  decide

theorem tenCorrect_falseNeg_numerator :
    Revision3Rates.numerator () .falseNeg tenCorrectRecords = 0 := by
  decide

theorem tenCorrect_falsePos_numerator :
    Revision3Rates.numerator () .falsePos tenCorrectRecords = 0 := by
  decide

/-- Current population is selection, not a rate: this fixture selects ten
labels. -/
theorem currentPopulation_fixture_count :
    (ChannelIdentity.currentPopulation (fun _ : Unit => currentMechanism)
      tenCurrentLabels).length = 10 := by
  decide

/-- Mapping the selected population to records preserves its count and is the
exact input on which the later rates are computed. -/
theorem recordsFor_length_eq_currentPopulation
    {κ V : Type*} (loaded : κ → ChannelIdentity.Mechanism)
    (labels : List (ChannelIdentity.Label κ V)) :
    (ChannelIdentity.recordsFor loaded labels).length =
      (ChannelIdentity.currentPopulation loaded labels).length := by
  simp [ChannelIdentity.recordsFor]

/-- The census's raw counted rates are zero on the all-correct fixture. -/
theorem census_raw_rate_fixture :
    (AIF.adjudicationRates tenCorrectRecords (fun _ : Unit => ())
      tenCorrect_fullyMeasured).falseNeg () = 0 ∧
    (AIF.adjudicationRates tenCorrectRecords (fun _ : Unit => ())
      tenCorrect_fullyMeasured).falsePos () = 0 := by
  constructor
  · simp [AIF.adjudicationRates, AdjudicationCounts.adjudicationRatesOf,
      AdjudicationCounts.rateAt, tenCorrect_falseNeg_cell,
      AdjudicationCounts.Cell.rate]
  · simp [AIF.adjudicationRates, AdjudicationCounts.adjudicationRatesOf,
      AdjudicationCounts.rateAt, tenCorrect_falsePos_cell,
      AdjudicationCounts.Cell.rate]

/-- Revision 3 uses the same ten records but Jeffreys smoothing changes both
rates from raw 0 to 1/12. -/
theorem revision3_rate_fixture :
    Revision3Rates.rate () .falseNeg tenCorrectRecords = 1 / 12 ∧
      Revision3Rates.rate () .falsePos tenCorrectRecords = 1 / 12 := by
  constructor <;>
    norm_num [Revision3Rates.rate, Revision3Rates.eligible,
      Revision3Rates.estimate, Revision3Rates.jeffreys,
      tenCorrect_falseNeg_denominator, tenCorrect_falsePos_denominator,
      tenCorrect_falseNeg_numerator, tenCorrect_falsePos_numerator]

/-- One fixture displays all three different quantities: population count 10,
raw false-negative rate 0, and Revision-3 false-negative rate 1/12. -/
theorem population_raw_revision3_are_different :
    (ChannelIdentity.currentPopulation (fun _ : Unit => currentMechanism)
        tenCurrentLabels).length = 10 ∧
      (AIF.adjudicationRates tenCorrectRecords (fun _ : Unit => ())
        tenCorrect_fullyMeasured).falseNeg () = 0 ∧
      Revision3Rates.rate () .falseNeg tenCorrectRecords = 1 / 12 := by
  exact ⟨currentPopulation_fixture_count, census_raw_rate_fixture.1,
    revision3_rate_fixture.1⟩

/-- On the successful machine-kernel branch, Revision-3 rates feed likelihood
as the rates field of the counted kernel. This is the census likelihood
carrier, but not the raw census `adjudicationRates` computation. -/
theorem revision3_likelihood_uses_reader_rates
    {κ V : Type*} [DecidableEq κ] [Fintype V] [DecidableEq V]
    (loaded : κ → ChannelIdentity.Mechanism)
    (labels : List (ChannelIdentity.Label κ V)) (classOf : V → κ)
    (kindOf : κ → AdjudicationCounts.ClassKind) (k : KernelAtCounts.CountedKernel V)
    (h : Revision3Rates.machineKernel loaded labels classOf kindOf = .ok k)
    (s o : Finset V) :
    Revision3Rates.likelihood loaded labels classOf kindOf s o =
      .ok (TokenObservation.tokenLikelihood k.rates s o) := by
  unfold Revision3Rates.likelihood
  rw [h]
  rfl

#print axioms holes_predictionError_eq_census
#print axioms machine_present_error_eq_census
#print axioms machine_present_exact_instance
#print axioms missing_variance_separates_machine_from_census
#print axioms currentPopulation_fixture_count
#print axioms recordsFor_length_eq_currentPopulation
#print axioms census_raw_rate_fixture
#print axioms revision3_rate_fixture
#print axioms population_raw_revision3_are_different
#print axioms revision3_likelihood_uses_reader_rates

end

end DarkTower.AIF.PredictionErrorRatesRelations
