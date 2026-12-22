import DarkTower.AIF.TermsMachine
import DarkTower.AIF.TermsRemaining
import DarkTower.AIF.TermsRemainingMachine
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
Jeffreys prior; it is a smoothed successor, not the raw census rate. The only
source given for the half count is the `Revision3Rates` module header
(`DarkTower/WarMachine/Proof2/Revision3Rates.lean:3-7`):

> Production A-S Revision 3: both reference cells must contain >=5 labels;
> the explicitly authorised Jeffreys prior supplies the posterior mean.

That header gives no literature file or bibliographic passage for the prior.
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

/-! ## General raw/Revision-3 comparison -/

/-- A nonempty paired cell is observed with exactly the numerator and
denominator used by Revision 3. -/
theorem cellOf_eq_observed_counts {κ V : Type*} [DecidableEq κ]
    (c : κ) (k : AdjudicationCounts.TruthKind)
    (rs : List (AdjudicationCounts.Record κ V))
    (hd : 0 < Revision3Rates.denominator c k rs) :
    AdjudicationCounts.cellOf c k rs =
      .observed (Revision3Rates.numerator c k rs)
        (Revision3Rates.denominator c k rs) := by
  unfold Revision3Rates.denominator at hd
  unfold AdjudicationCounts.cellOf Revision3Rates.numerator
  rw [if_neg]
  · rfl
  · simpa [List.isEmpty_iff] using List.ne_nil_of_length_pos hd

/-- Revision-3 eligibility (five records in each cell) supplies both cells
required by the raw `FullyMeasured` carrier. -/
theorem revision_eligibility_implies_fullyMeasured
    {κ V : Type*} [DecidableEq κ] [Fintype V] [DecidableEq V]
    (classOf : V → κ) (rs : List (AdjudicationCounts.Record κ V))
    (h : ∀ v, Revision3Rates.eligible (classOf v) rs) :
    AdjudicationCounts.FullyMeasured rs classOf := by
  intro v
  have hfn : 0 < Revision3Rates.denominator (classOf v) .falseNeg rs :=
    lt_of_lt_of_le (by decide) (h v).1
  have hfp : 0 < Revision3Rates.denominator (classOf v) .falsePos rs :=
    lt_of_lt_of_le (by decide) (h v).2
  constructor
  · rw [cellOf_eq_observed_counts _ _ _ hfn]
    simp [AdjudicationCounts.Cell.rate]
  · rw [cellOf_eq_observed_counts _ _ _ hfp]
    simp [AdjudicationCounts.Cell.rate]

/-- The exact closed form computed by `Revision3Rates.rate` on its eligible
domain. The denominator is `d + 1`, not `d + 1/2`. -/
theorem revision3_rate_closed_form {κ V : Type*} [DecidableEq κ]
    (c : κ) (k : AdjudicationCounts.TruthKind)
    (rs : List (AdjudicationCounts.Record κ V))
    (h : Revision3Rates.eligible c rs) :
    Revision3Rates.rate c k rs =
      (((Revision3Rates.numerator c k rs : ℚ) + 1 / 2) /
        ((Revision3Rates.denominator c k rs : ℚ) + 1) : ℚ) := by
  simp [Revision3Rates.rate, h, Revision3Rates.estimate,
    Revision3Rates.jeffreys]

/-- On the common domain, the raw census field and Revision 3 use the same
`n,d`; the former is `n/d` and the latter is `(n+1/2)/(d+1)`. -/
theorem raw_and_revision3_closed_forms
    {κ V : Type*} [DecidableEq κ] [Fintype V] [DecidableEq V]
    (rs : List (AdjudicationCounts.Record κ V)) (classOf : V → κ)
    (hfull : AdjudicationCounts.FullyMeasured rs classOf)
    (v : V) (k : AdjudicationCounts.TruthKind)
    (heligible : Revision3Rates.eligible (classOf v) rs) :
    (match k with
      | .falseNeg => (AIF.adjudicationRates rs classOf hfull).falseNeg v
      | .falsePos => (AIF.adjudicationRates rs classOf hfull).falsePos v) =
        (((Revision3Rates.numerator (classOf v) k rs : ℚ) /
          (Revision3Rates.denominator (classOf v) k rs : ℚ) : ℚ) : ℝ) ∧
      Revision3Rates.rate (classOf v) k rs =
        (((Revision3Rates.numerator (classOf v) k rs : ℚ) + 1 / 2) /
          ((Revision3Rates.denominator (classOf v) k rs : ℚ) + 1) : ℚ) := by
  have hd : 0 < Revision3Rates.denominator (classOf v) k rs := by
    cases k
    · exact lt_of_lt_of_le (by decide) heligible.1
    · exact lt_of_lt_of_le (by decide) heligible.2
  constructor
  · cases k <;>
      simp [AIF.adjudicationRates,
        AdjudicationCounts.adjudicationRatesOf,
        AdjudicationCounts.rateAt,
        cellOf_eq_observed_counts _ _ _ hd,
        AdjudicationCounts.Cell.rate]
  · exact revision3_rate_closed_form _ _ _ heligible

/-- Raw `n/d` and Jeffreys-smoothed `(n+1/2)/(d+1)` agree exactly at a
half-error cell: `2*n = d`. -/
theorem raw_eq_jeffreys_iff (n d : ℕ) (hd : 0 < d) :
    (n : ℚ) / d = Revision3Rates.jeffreys n d ↔ 2 * n = d := by
  rw [Revision3Rates.jeffreys]
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hd1q : (d : ℚ) + 1 ≠ 0 := by positivity
  constructor
  · intro h
    field_simp [hdq, hd1q] at h
    exact_mod_cast (show (2 : ℚ) * n = d by linarith)
  · intro h
    have hq : (2 : ℚ) * n = d := by exact_mod_cast h
    field_simp [hdq, hd1q]
    linarith

/-- Consequently, on the common record domain the census field and Revision 3
agree iff exactly half the paired records are errors. -/
theorem census_rate_eq_revision3_iff_half_errors
    {κ V : Type*} [DecidableEq κ] [Fintype V] [DecidableEq V]
    (rs : List (AdjudicationCounts.Record κ V)) (classOf : V → κ)
    (hfull : AdjudicationCounts.FullyMeasured rs classOf)
    (v : V) (k : AdjudicationCounts.TruthKind)
    (heligible : Revision3Rates.eligible (classOf v) rs) :
    ((match k with
      | .falseNeg => (AIF.adjudicationRates rs classOf hfull).falseNeg v
      | .falsePos => (AIF.adjudicationRates rs classOf hfull).falsePos v) =
        Revision3Rates.rate (classOf v) k rs) ↔
      2 * Revision3Rates.numerator (classOf v) k rs =
        Revision3Rates.denominator (classOf v) k rs := by
  have forms := raw_and_revision3_closed_forms rs classOf hfull v k heligible
  rw [forms.1, forms.2]
  have hd : 0 < Revision3Rates.denominator (classOf v) k rs := by
    cases k
    · exact lt_of_lt_of_le (by decide) heligible.1
    · exact lt_of_lt_of_le (by decide) heligible.2
  norm_cast
  simpa [Revision3Rates.jeffreys] using
    raw_eq_jeffreys_iff
      (Revision3Rates.numerator (classOf v) k rs)
      (Revision3Rates.denominator (classOf v) k rs) hd

/-- Revision-3 smoothing is always strictly internal to the unit interval,
including cells whose raw rate is the endpoint zero or one. -/
theorem revision3_rate_strict_bounds_of_eligible {κ V : Type*} [DecidableEq κ]
    (c : κ) (k : AdjudicationCounts.TruthKind)
    (rs : List (AdjudicationCounts.Record κ V))
    (h : Revision3Rates.eligible c rs) :
    0 < Revision3Rates.rate c k rs ∧ Revision3Rates.rate c k rs < 1 := by
  simp only [Revision3Rates.rate, h, if_true]
  exact_mod_cast Revision3Rates.estimate_bounds c k rs

/-- Raw rates attain both endpoints: the existing all-correct fixture gives
zero, and flipping all five present verdicts gives one. -/
def tenFalseNegativeRecords : List (AdjudicationCounts.Record Unit Unit) :=
  (List.range 10).map fun i =>
    { tokenClass := ()
      subject := ()
      recorded := some false
      admitted := some (if i < 5 then .present else .absent) }

theorem raw_rate_can_be_zero_or_one :
    (AIF.adjudicationRates tenCorrectRecords (fun _ : Unit => ())
      tenCorrect_fullyMeasured).falseNeg () = 0 ∧
    (∃ h : AdjudicationCounts.FullyMeasured tenFalseNegativeRecords
          (fun _ : Unit => ()),
      (AIF.adjudicationRates tenFalseNegativeRecords (fun _ : Unit => ()) h).falseNeg () = 1) := by
  refine ⟨census_raw_rate_fixture.1, ?_⟩
  have hfull : AdjudicationCounts.FullyMeasured tenFalseNegativeRecords
      (fun _ : Unit => ()) := by
    intro v
    cases v
    decide
  refine ⟨hfull, ?_⟩
  have hcell : AdjudicationCounts.cellOf () .falseNeg
      tenFalseNegativeRecords = .observed 5 5 := by decide
  norm_num [AIF.adjudicationRates, AdjudicationCounts.adjudicationRatesOf,
    AdjudicationCounts.rateAt, hcell, AdjudicationCounts.Cell.rate]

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
#print axioms revision_eligibility_implies_fullyMeasured
#print axioms revision3_rate_closed_form
#print axioms raw_and_revision3_closed_forms
#print axioms raw_eq_jeffreys_iff
#print axioms census_rate_eq_revision3_iff_half_errors
#print axioms revision3_rate_strict_bounds_of_eligible
#print axioms raw_rate_can_be_zero_or_one

end

end DarkTower.AIF.PredictionErrorRatesRelations
