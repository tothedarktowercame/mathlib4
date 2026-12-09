import DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtMachine

/-!
# One observed step of a want cascade, and its free energy (R8)

## The sources

* Friston et al. 2017, futon2 `holes/labs/wm-contract/refs/friston2017.txt:364–372`: "the policy
  is a random variable that has to be inferred. In other words, the agent entertains competing
  hypotheses or models of its behavior in terms of policies", and "we assume that the agent
  keeps a separate record of expected states—in the past and future—for each allowable policy".
  The past half of that record, for one policy, is the list of steps
  `Proof2.PrefixFreeEnergyAtMachine.prefixF` sums.
* Da Costa et al. 2020, `refs/dacosta2020.txt:264–271` (footnotes 3 and 4): the surprise of an
  outcome under a generative model is `− log p(o)`, and the model evidence is `p(o)`, "the
  probability of observed outcomes according to the model".
* Counts to a chance: Parr et al. 2022 eq. (7.10), as cited in `WantCascadeAcceptance` and
  `PatternTheta`. The chance `θ` below is the one the want scorer used for the pattern when the
  cascade was chosen.

## What this module states

After a click closes, a reader is asked of each pattern of the chosen cascade whether it is in
effect. One answer is one step of that cascade:

* the state is whether the pattern is in effect (`Bool`), with prior chance `θ`;
* the state does not move between the choice and the reading (`stay`);
* the observation is the reader's answer (`Bool`), with the reader's false-negative rate `fn`
  and false-positive rate `fp` as the likelihood (`readerKernel`);
* the posterior is the exact one.

`wantStep_F`: the step's free energy is `− log` of the chance the model gave the answer,
`verdictChance`. With a reader who is never wrong (`fn = fp = 0`) that chance is `θ` for "in
effect" and `1 − θ` for "not in effect" (`verdictChance_exact_reader`).

No passage was found for two things this module takes as the model's own choices: that one
reader answer about one pattern is the unit of observation of a want cascade, and that the
pattern's state does not change between the choice and the reading.

The step's `supply` is `Supply.measured fn fp`: `checkStep` admits no other supply, so a
cascade whose reader rates were assumed and not measured has no admitted step and no `F`
(`prefixF` gives `noAdmittedSteps`). This module does not say where the rates come from.
-/

namespace DarkTower.WarMachine.WantStep

open DarkTower.WarMachine
open DarkTower.WarMachine.ExactBeliefTrajectory
open DarkTower.WarMachine.PolicyVariationalFreeEnergy
open DarkTower.WarMachine.Proof2.CascadePolicySet (PolicyKey)
open DarkTower.WarMachine.Proof2.AdjudicationCounts (Supply)
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtMachine

noncomputable section

/-- The reader's likelihood: the chance of each answer given whether the pattern is in effect.
`fn` is the chance of answering "not in effect" when it is; `fp` the chance of answering "in
effect" when it is not. -/
def readerKernel (fn fp : ℝ) : Bool → Bool → ℝ
  | true, true => 1 - fn
  | true, false => fn
  | false, true => fp
  | false, false => 1 - fp

/-- The pattern's state does not move between the choice and the reading. -/
def stay : Bool → Bool → ℝ := fun a x => if a = x then 1 else 0

/-- The prior over the pattern's state: in effect with chance `θ`. -/
def prior (θ : ℝ) : Bool → ℝ := fun b => if b then θ else 1 - θ

/-- The chance the model gives each reader answer. -/
def verdictChance (θ fn fp : ℝ) : Bool → ℝ
  | true => (1 - fn) * θ + fp * (1 - θ)
  | false => fn * θ + (1 - fp) * (1 - θ)

theorem predictedState_stay (θ : ℝ) (x : Bool) : predictedState stay (prior θ) x = prior θ x := by
  cases x <;> simp [predictedState, stay, prior]

theorem observationProbability_eq (θ fn fp : ℝ) (o : Bool) :
    observationProbability (readerKernel fn fp) stay o (prior θ) = verdictChance θ fn fp o := by
  cases o <;>
    simp [observationProbability, predictedState_stay, readerKernel, prior, verdictChance]

/-- A reader who is never wrong: the answer's chance is the pattern's chance. -/
theorem verdictChance_exact_reader (θ : ℝ) :
    verdictChance θ 0 0 true = θ ∧ verdictChance θ 0 0 false = 1 - θ := by
  constructor <;> simp [verdictChance]

/-- The exact posterior over the pattern's state after the answer `o`. -/
def posteriorAfter (θ fn fp : ℝ) (o : Bool) : Bool → ℝ := fun x =>
  readerKernel fn fp x o * predictedState stay (prior θ) x /
    observationProbability (readerKernel fn fp) stay o (prior θ)

variable {M P : Type*} [DecidableEq M] [DecidableEq P]

/-- One reader answer `o` about one pattern occurrence of the cascade `π`, the pattern having
had chance `θ` when the cascade was chosen, read by a reader with measured rates `fn`, `fp`. -/
def wantStep (π : PolicyKey M P) (occurrence : String × String) (θ : ℝ) (fn fp : ℚ) (o : Bool) :
    Step M P Bool Bool where
  policy := π
  occurrence := occurrence
  supply := .measured fn fp
  o := o
  A := readerKernel fn fp
  B := stay
  sPrev := prior θ
  q := posteriorAfter θ fn fp o

omit [DecidableEq M] [DecidableEq P] in
theorem wantStep_measured (π : PolicyKey M P) (occ : String × String) (θ : ℝ) (fn fp : ℚ)
    (o : Bool) : (wantStep π occ θ fn fp o).measured = true := rfl

/-- **The step's free energy is the surprise of the answer.** With `θ`, `fn` and `fp` each a
chance and the answer not ruled out by the model, the step's `F` is `− log` of the chance the
model gave the answer. -/
theorem wantStep_F (π : PolicyKey M P) (occ : String × String) (θ : ℝ) (fn fp : ℚ) (o : Bool)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hfn0 : 0 ≤ fn) (hfn1 : fn ≤ 1)
    (hfp0 : 0 ≤ fp) (hfp1 : fp ≤ 1) (hZ : 0 < verdictChance θ fn fp o) :
    stepF (wantStep π occ θ fn fp o) = ↑(-Real.log (verdictChance θ fn fp o)) := by
  have hZ' : 0 < observationProbability (readerKernel fn fp) stay o (prior θ) := by
    rw [observationProbability_eq]; exact hZ
  have r1 : (0 : ℝ) ≤ fn := by exact_mod_cast hfn0
  have r2 : (fn : ℝ) ≤ 1 := by exact_mod_cast hfn1
  have r3 : (0 : ℝ) ≤ fp := by exact_mod_cast hfp0
  have r4 : (fp : ℝ) ≤ 1 := by exact_mod_cast hfp1
  have h := stepF_eq_negLogEvidence (wantStep π occ θ fn fp o)
    (by intro x; cases x <;> cases o <;> simp only [wantStep, readerKernel] <;> linarith)
    (by intro a x; simp only [wantStep, stay]; split_ifs <;> norm_num)
    (by intro a; cases a <;> simp [wantStep, stay])
    (by intro a; cases a <;> simp [wantStep, prior] <;> linarith)
    (by simp [wantStep, prior])
    hZ'
    (by simp only [wantStep, exactUpdate, if_neg hZ'.ne']; rfl)
  rw [h]
  simp [wantStep, observationProbability_eq]

omit [DecidableEq M] [DecidableEq P] in
/-- A cascade's `F` over one admitted answer is that answer's surprise: the sum in `prefixF`
starts from it (`sumF_cons`). -/
theorem sumF_wantStep_singleton (π : PolicyKey M P) (occ : String × String) (θ : ℝ) (fn fp : ℚ)
    (o : Bool) :
    sumF [wantStep π occ θ fn fp o] = stepF (wantStep π occ θ fn fp o) := by
  simp [sumF]

/-- **A cascade with one admitted answer has an `F`, and it is that answer's surprise.** The
step passes every check of `checkStep` (measured rates, its own policy, a first occurrence, the
exact posterior), so `prefixF` returns the sum and not an absence. -/
theorem prefixF_wantStep_singleton (π : PolicyKey M P) (occ : String × String) (θ : ℝ)
    (fn fp : ℚ) (o : Bool)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hfn0 : 0 ≤ fn) (hfn1 : fn ≤ 1)
    (hfp0 : 0 ≤ fp) (hfp1 : fp ≤ 1) (hZ : 0 < verdictChance θ fn fp o) :
    prefixF π [wantStep π occ θ fn fp o] = .ok ↑(-Real.log (verdictChance θ fn fp o)) := by
  have hZ' : observationProbability (readerKernel fn fp) stay o (prior θ) ≠ 0 := by
    rw [observationProbability_eq]; exact hZ.ne'
  have hupd : exactUpdate (wantStep π occ θ fn fp o).A (wantStep π occ θ fn fp o).B
      (wantStep π occ θ fn fp o).o (wantStep π occ θ fn fp o).sPrev
        = some (wantStep π occ θ fn fp o).q := by
    simp only [wantStep, exactUpdate, if_neg hZ']; rfl
  have hcheck : checkStep π [] none (wantStep π occ θ fn fp o) = none := by
    have hm := wantStep_measured π occ θ fn fp o
    simp only [checkStep, hm, hupd]
    simp
    rfl
  have hF := wantStep_F π occ θ fn fp o hθ0 hθ1 hfn0 hfn1 hfp0 hfp1 hZ
  simp [prefixF, admittedPrefix, admitFrom, hcheck, sumF, hF]

end

end DarkTower.WarMachine.WantStep
