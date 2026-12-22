import DarkTower.AIF.TermsRemaining
import DarkTower.AIF.TermsRemainingMachine
import DarkTower.WarMachine.MachineTemperature
import DarkTower.WarMachine.R20Graph
import DarkTower.WarMachine.CommitmentTemperature
import DarkTower.WarMachine.PolicySelection
import DarkTower.WarMachine.PrecisionFromObservation

/-!
# Policy and channel precision: census relations

Friston et al. 2017 states immediately after eq. (2.7):
`γ = 1/β, and π0 = σ (−γ · G)` (`refs/friston2017.txt:683-684`).  It later
calls β the temperature (inverse precision) and repeats `β = 1/γ`
(`refs/friston2017.txt:780-786`).  Friston et al. 2016 gives the same inverse
relation in its eq. (7) region (`refs/friston2016.txt:413-419`).

For sensory channels, Buckley et al. 2017 says each prediction error is
multiplied by inverse variance, weighting its relative confidence, and that
this inverse variance is precision (`refs/buckley2017.txt:786-797`).  Eq. (84)
defines the precisions as inverse variances (`refs/buckley2017.txt:2094-2102`).

The census policy carrier is `PolicyPrecision.PolicyTemperature`, a positive
β, with `policyPrecision = 1/β`.  The machine options have three modes; only
the `variationalBetaGamma` arm and its `variationalBeta` field denote this β.
The other fields configure engineering spread/gain laws and are not policy
precision.  `R20Graph.PolicyTemperature` adds provenance but no positivity
constraint.  `CommitmentTemperature.Temperature` is a natural-number test
code whose represented positive temperature is `τ+1`.

The census channel carrier `AIF.ChannelPrecision` is definitionally the same
type as `Holes.PrecisionMap`: one nonnegative real per channel.  It is not the
strictly positive policy precision γ and not the likelihood precision ζ.
-/

namespace DarkTower.AIF.PrecisionRelations

open DarkTower.AIF
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyPrecision
open DarkTower.WarMachine.MachineTemperature

noncomputable section

/-! ## Machine temperature options -/

/-- Extract only the variational β arm. Missing, nonfinite, zero, and negative
β refuse; spread and gain modes are different laws and do not map. -/
def ofTemperatureOpts (opts : TemperatureOpts) : Option PolicyTemperature :=
  match opts.mode, opts.variationalBeta with
  | .variationalBetaGamma, some (.finite beta) =>
      if h : 0 < beta then some ⟨beta, h⟩ else none
  | _, _ => none

theorem variational_opts_exact (beta tauMin spread gain : ℝ) (hbeta : 0 < beta) :
    ofTemperatureOpts
      ⟨.variationalBetaGamma, tauMin, spread, gain, some (.finite beta)⟩ =
      some ⟨beta, hbeta⟩ := by
  simp [ofTemperatureOpts, hbeta]

theorem variational_opts_admissible_iff (beta tauMin spread gain : ℝ) :
    (∃ t, ofTemperatureOpts
      ⟨.variationalBetaGamma, tauMin, spread, gain, some (.finite beta)⟩ = some t) ↔
      0 < beta := by
  simp [ofTemperatureOpts]

/-- If extraction succeeds, its β is exactly the value returned by the
machine's variational temperature law. -/
theorem temperatureOpts_machine_agree (opts : TemperatureOpts) (t : PolicyTemperature)
    (h : ofTemperatureOpts opts = some t) :
    machineTemperature opts = .ok t.beta := by
  unfold ofTemperatureOpts at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  next beta =>
    injection h with ht
    subst t
    simp [machineTemperature, *]

/-- Extraction is single-valued on the carried β. -/
theorem temperatureOpts_beta_unique (opts : TemperatureOpts) (t u : PolicyTemperature)
    (ht : ofTemperatureOpts opts = some t) (hu : ofTemperatureOpts opts = some u) :
    t.beta = u.beta := by
  rw [ht] at hu
  injection hu with htu
  exact congrArg PolicyTemperature.beta htu

private def optsA : TemperatureOpts :=
  ⟨.variationalBetaGamma, 0, 7, 3, some (.finite (1 / 4))⟩

private def optsB : TemperatureOpts :=
  ⟨.variationalBetaGamma, 9, 11, 5, some (.finite (1 / 4))⟩

/-- The adapter deliberately drops `tauMin`, spread temperature, and gain. -/
theorem temperatureOpts_dropped_fields_witness :
    optsA ≠ optsB ∧ ofTemperatureOpts optsA = ofTemperatureOpts optsB := by
  constructor
  · intro h
    have := congrArg TemperatureOpts.tauMin h
    norm_num [optsA, optsB] at this
  · simp [optsA, optsB, ofTemperatureOpts]

theorem temperatureOpts_quarter_gamma_four :
    ∃ t, ofTemperatureOpts optsA = some t ∧ policyPrecision t = 4 := by
  refine ⟨⟨1 / 4, by norm_num⟩, ?_, ?_⟩
  · norm_num [optsA, ofTemperatureOpts]
  · norm_num [policyPrecision]

/-! ## R20 provenance-bearing temperature -/

def ofGraphPolicyTemperature (t : R20Graph.PolicyTemperature) (h : 0 < t.value) :
    PolicyTemperature := ⟨t.value, h⟩

theorem ofGraphPolicyTemperature_beta (t : R20Graph.PolicyTemperature)
    (h : 0 < t.value) : (ofGraphPolicyTemperature t h).beta = t.value := rfl

theorem ofGraphPolicyTemperature_value_injective
    {t u : R20Graph.PolicyTemperature} {ht : 0 < t.value} {hu : 0 < u.value}
    (h : ofGraphPolicyTemperature t ht = ofGraphPolicyTemperature u hu) :
    t.value = u.value := by
  exact congrArg PolicyTemperature.beta h

private def graphTempA : R20Graph.PolicyTemperature :=
  ⟨2, .selection, 1⟩

private def graphTempB : R20Graph.PolicyTemperature :=
  ⟨2, .node .precision, 2⟩

/-- Producer and run provenance are absent from the census carrier. -/
theorem graph_temperature_dropped_provenance :
    graphTempA ≠ graphTempB ∧
      ofGraphPolicyTemperature graphTempA (by norm_num [graphTempA]) =
        ofGraphPolicyTemperature graphTempB (by norm_num [graphTempB]) := by
  constructor
  · intro h
    have := congrArg R20Graph.PolicyTemperature.runId h
    norm_num [graphTempA, graphTempB] at this
  · rfl

theorem graph_temperature_two_gamma_half :
    policyPrecision (ofGraphPolicyTemperature graphTempA (by norm_num [graphTempA])) = 1 / 2 := by
  norm_num [policyPrecision, ofGraphPolicyTemperature, graphTempA]

/-! ## Natural-number behavioural-test temperature -/

def ofCommitmentTemperature (tau : CommitmentTemperature.Temperature) : PolicyTemperature :=
  ⟨((tau + 1 : Nat) : ℝ), by positivity⟩

theorem ofCommitmentTemperature_injective {tau rho : CommitmentTemperature.Temperature}
    (h : ofCommitmentTemperature tau = ofCommitmentTemperature rho) : tau = rho := by
  have hb := congrArg PolicyTemperature.beta h
  norm_num [ofCommitmentTemperature] at hb
  omega

theorem commitment_temperature_one_gamma_half :
    policyPrecision (ofCommitmentTemperature 1) = 1 / 2 := by
  norm_num [policyPrecision, ofCommitmentTemperature]

/-! ## Posterior temperature solved from an observation -/

def ofPrecisionTick {P : Type*} [Fintype P]
    (r : PrecisionFromObservation.TickRecord P) (h : PrecisionFromObservation.Conforms r) :
    PolicyTemperature :=
  ⟨r.betaPosterior, h.2.2.1.1⟩

theorem ofPrecisionTick_beta {P : Type*} [Fintype P]
    (r : PrecisionFromObservation.TickRecord P) (h : PrecisionFromObservation.Conforms r) :
    (ofPrecisionTick r h).beta = r.betaPosterior := rfl

theorem ofPrecisionTick_value_injective {P : Type*} [Fintype P]
    {r s : PrecisionFromObservation.TickRecord P}
    {hr : PrecisionFromObservation.Conforms r} {hs : PrecisionFromObservation.Conforms s}
    (h : ofPrecisionTick r hr = ofPrecisionTick s hs) :
    r.betaPosterior = s.betaPosterior := by
  exact congrArg PolicyTemperature.beta h

theorem ofPrecisionTick_gamma {P : Type*} [Fintype P]
    (r : PrecisionFromObservation.TickRecord P) (h : PrecisionFromObservation.Conforms r) :
    policyPrecision (ofPrecisionTick r h) = 1 / r.betaPosterior := rfl

/-! ## Channel precision -/

def ofPrecisionMap (p : Holes.PrecisionMap) : ChannelPrecision := p

def toPrecisionMap (p : ChannelPrecision) : Holes.PrecisionMap := p

theorem precisionMap_roundtrip (p : Holes.PrecisionMap) :
    toPrecisionMap (ofPrecisionMap p) = p := rfl

theorem channelPrecision_roundtrip (p : ChannelPrecision) :
    ofPrecisionMap (toPrecisionMap p) = p := rfl

theorem precisionMap_value (p : Holes.PrecisionMap) (k : Holes.Channel) :
    (ofPrecisionMap p k).value = (p k).value := rfl

private def channelTwo : Holes.PrecisionMap := fun _ => ⟨2, by norm_num⟩

theorem channel_precision_two_example (k : Holes.Channel) :
    (ofPrecisionMap channelTwo k).value = 2 := rfl

end
end DarkTower.AIF.PrecisionRelations

#print axioms DarkTower.AIF.PrecisionRelations.temperatureOpts_machine_agree
#print axioms DarkTower.AIF.PrecisionRelations.temperatureOpts_dropped_fields_witness
#print axioms DarkTower.AIF.PrecisionRelations.ofGraphPolicyTemperature_value_injective
#print axioms DarkTower.AIF.PrecisionRelations.graph_temperature_dropped_provenance
#print axioms DarkTower.AIF.PrecisionRelations.ofCommitmentTemperature_injective
#print axioms DarkTower.AIF.PrecisionRelations.ofPrecisionTick_value_injective
#print axioms DarkTower.AIF.PrecisionRelations.precisionMap_roundtrip
