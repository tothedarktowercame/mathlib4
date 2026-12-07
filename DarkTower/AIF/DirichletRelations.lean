import DarkTower.WarMachine.DirichletLearning
import DarkTower.WarMachine.ScanLearning
import DarkTower.WarMachine.PatternTheta

/-!
# Relations among Dirichlet concentration carriers

Da Costa et al. 2020 describe the slow concentration update
(`refs/dacosta2020.txt:943-955`):

> In computational terms, these are the dynamics for evidence accumulation of Dirichlet parameters at time t. Since
> synaptic plasticity dynamics occur at a much slower pace than perceptual inference, it is computationally much cheaper
> – in numerical simulations – to do a one-step belief update at the end of each trial of observation epochs. Explicitly,
> setting the free energy gradient to zero at the end of the trial gives the following update for Dirichlet parameters:
> a=a+               oτ ⊗ sτ                                                     (21)
> After which, the prior beliefs P (A) are updated to the approximate posterior beliefs Q(A) for the subsequent trial.
> Note that in particular, the update counts the number of times a specific mapping between states and observations has
> been observed. Interestingly, this is formally identical to associative or Hebbian plasticity.

Friston et al. 2016 describe the corresponding learning schedule
(`refs/friston2016.txt:436-441`):

> epochs) the expected (concentration) parameters are updated to                    beliefs about the initial state and selected policy accumulate evi-
> mediate learning over trials. These updates are remarkably simple                 dence by simply counting the number of times they occur. In other
> and have intuitive (neurobiological) interpretations:                             words, if a particular state or policy is encountered frequently, it
>     Updating hidden states correspond to state estimation, under                  will come to dominate posterior expectations. This mediates con-
> each policy. Because each expectation is informed by expecta-                     text learning (in terms of the initial state) and habit learning (in terms
> tions about past and future states, this scheme has the form of a                 of policy selection). In practice, the learning updates are performed

The census carrier is `DirichletLearning.DirichletParams`: a strictly positive
outcome-by-state array. `AIF.likelihoodLearning` consumes the array through
its `conc` field and updates it with `DirichletLearning.accumulate`.
-/

namespace DarkTower.AIF.DirichletRelations

open DarkTower.WarMachine
open DarkTower.WarMachine.DirichletLearning

noncomputable section

/-! ## The list carrier in `Holes` -/

/-- A positive nonempty list is one state-column of a census array, indexed by
its positions. -/
def holesToCensus (xs : Holes.DirichletConcentrations) :
    DirichletParams (Fin xs.1.length) Unit where
  conc i _ := xs.1.get i
  pos i _ := xs.2.2 _ (List.get_mem xs.1 i)

/-- Read the sole census column back in its original positional order. -/
def censusToList (xs : Holes.DirichletConcentrations) : List ℝ :=
  List.ofFn fun i => (holesToCensus xs).conc i ()

/-- The positional adapter loses no concentrations. -/
theorem holes_roundtrip (xs : Holes.DirichletConcentrations) :
    censusToList xs = xs.1 := by
  simp [censusToList, holesToCensus]

/-- Strict positivity is the same condition on both carriers. -/
theorem holes_positivity_iff (xs : Holes.DirichletConcentrations) (i : Fin xs.1.length) :
    0 < (holesToCensus xs).conc i () ↔ 0 < xs.1.get i := by
  rfl

/-- Normalising a list entry is exactly normalising the corresponding census
column entry. -/
theorem holes_expectedValue_eq (xs : Holes.DirichletConcentrations)
    (i : Fin xs.1.length) :
    xs.1.get i / xs.1.sum =
      (holesToCensus xs).conc i () / ∑ j, (holesToCensus xs).conc j () := by
  simp [holesToCensus, ← List.sum_ofFn]

/-! ## `ScanLearning` -/

/-- `ScanLearning.scanAccumulate` is not another carrier or update: it is the
census `step` specialised to an outcome-count vector and a state posterior. -/
theorem scanAccumulate_eq_step {O S : Type*} (prior : DirichletParams O S)
    (counts : O → ℕ) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) :
    ScanLearning.scanAccumulate prior counts q hq =
      step prior (fun o => counts o, q) (fun _ => Nat.cast_nonneg _) hq := rfl

/-- Consequently the specialised update agrees cell-by-cell with the census
update equation. -/
theorem scanAccumulate_cell {O S : Type*} (prior : DirichletParams O S)
    (counts : O → ℕ) (q : S → ℝ) (hq : ∀ s, 0 ≤ q s) (o : O) (s : S) :
    (ScanLearning.scanAccumulate prior counts q hq).conc o s =
      prior.conc o s + counts o * q s :=
  ScanLearning.scanAccumulate_conc prior counts q hq o s

/-! ## The click's rational Beta reading -/

/-- A binary success/failure reading is a two-outcome census column.  The
attestation is deliberately not part of a concentration array. -/
def thetaToCensus (r : PatternTheta.ThetaReading) : DirichletParams Bool Unit where
  conc b _ := if b then (r.priorS : ℝ) else (r.priorF : ℝ)
  pos b _ := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact_mod_cast r.failure_positive
    · simp only [↓reduceIte]
      exact_mod_cast r.success_positive

@[simp] theorem thetaToCensus_true (r : PatternTheta.ThetaReading) :
    (thetaToCensus r).conc true () = r.priorS := by
  simp [thetaToCensus]

@[simp] theorem thetaToCensus_false (r : PatternTheta.ThetaReading) :
    (thetaToCensus r).conc false () = r.priorF := by
  simp [thetaToCensus]

/-- The map preserves and reflects the two positive concentration conditions. -/
theorem theta_positivity_iff (r : PatternTheta.ThetaReading) :
    (0 < (thetaToCensus r).conc true () ∧ 0 < (thetaToCensus r).conc false ()) ↔
      (0 < (r.priorS : ℝ) ∧ 0 < (r.priorF : ℝ)) := by
  simp

/-- The Beta posterior mean is the normalized true-outcome concentration. -/
theorem thetaOf_eq_expectedValue (r : PatternTheta.ThetaReading) (xs : List Bool) :
    (PatternTheta.thetaOf r xs : ℝ) =
      ((r.priorS : ℝ) + PatternTheta.successes xs) /
        (((r.priorS : ℝ) + PatternTheta.successes xs) +
          ((r.priorF : ℝ) + PatternTheta.failures xs)) := by
  norm_cast

/-- The click's Beta(1/2,1/2) prior followed by one success has the exact
two-outcome Dirichlet expectation 3/4. -/
theorem click_beta_one_success :
    (PatternTheta.thetaOf PatternTheta.clickReading [true] : ℝ) = 3 / 4 := by
  norm_num [PatternTheta.thetaOf, PatternTheta.clickReading,
    PatternTheta.successes, PatternTheta.failures]

/-- The same exact value is obtained by applying the census one-hot update to
the click's two-outcome concentration column. -/
theorem click_census_one_success :
    let post := step (thetaToCensus PatternTheta.clickReading)
      ((fun b : Bool => if b then 1 else 0), (fun _ : Unit => 1))
      (by intro b; cases b <;> norm_num) (by intro; norm_num)
    post.conc true () / (post.conc true () + post.conc false ()) = 3 / 4 := by
  norm_num [step, thetaToCensus, PatternTheta.clickReading]

/-- Attestation is information the census carrier drops: two distinct readings
can have exactly the same concentration array. -/
theorem theta_attestation_is_dropped :
    let r₁ : PatternTheta.ThetaReading := ⟨1, 1, by norm_num, by norm_num, "first"⟩
    let r₂ : PatternTheta.ThetaReading := ⟨1, 1, by norm_num, by norm_num, "second"⟩
    r₁ ≠ r₂ ∧ thetaToCensus r₁ = thetaToCensus r₂ := by
  dsimp
  constructor
  · intro h
    have := congrArg PatternTheta.ThetaReading.readingAttestation h
    simp at this
  · apply DirichletLearning.ext
    intro o s
    cases o <;> cases s <;> rfl

/-! ## Natural-number `R15TemporalHierarchy.BetaCounts` -/

/-- An R15 pair embeds in the census only on the positive-count domain; unlike
the census carrier, the source structure itself permits zero. -/
def betaCountsToCensus (c : R15TemporalHierarchy.BetaCounts)
    (ha : 0 < c.alpha) (hb : 0 < c.beta) : DirichletParams Bool Unit where
  conc b _ := if b then c.alpha else c.beta
  pos b _ := by cases b <;> simp_all

/-- Positivity of the embedded cells is equivalent to positivity of both
natural counts. -/
theorem betaCounts_positivity_iff (c : R15TemporalHierarchy.BetaCounts) :
    (0 < (c.alpha : ℝ) ∧ 0 < (c.beta : ℝ)) ↔ (0 < c.alpha ∧ 0 < c.beta) := by
  exact_mod_cast Iff.rfl

/-- The binary census expectation is the familiar Beta mean. -/
theorem betaCounts_expectedValue (c : R15TemporalHierarchy.BetaCounts)
    (ha : 0 < c.alpha) (hb : 0 < c.beta) :
    (betaCountsToCensus c ha hb).conc true () /
        ((betaCountsToCensus c ha hb).conc true () +
          (betaCountsToCensus c ha hb).conc false ()) =
      (c.alpha : ℝ) / (c.alpha + c.beta : ℝ) := by
  simp [betaCountsToCensus]

/-- A successful R15 update is exactly addition of one to the true-outcome
cell; failure is the analogous false-outcome statement. -/
theorem betaCounts_update_cells (c : R15TemporalHierarchy.BetaCounts)
    (succeeded : Bool) :
    let c' := R15TemporalHierarchy.updatedCounts c succeeded
    (c'.alpha : ℝ) = c.alpha + (if succeeded then 1 else 0) ∧
      (c'.beta : ℝ) = c.beta + (if succeeded then 0 else 1) := by
  cases succeeded <;> simp [R15TemporalHierarchy.updatedCounts]

/-- R15's update is the census one-hot update cell-by-cell on the positive
domain. -/
theorem betaCounts_update_eq_census_step (c : R15TemporalHierarchy.BetaCounts)
    (ha : 0 < c.alpha) (hb : 0 < c.beta) (succeeded b : Bool) :
    (step (betaCountsToCensus c ha hb)
      ((fun outcome : Bool => if outcome = succeeded then 1 else 0),
        (fun _ : Unit => 1))
      (by intro outcome; dsimp; split <;> norm_num) (by intro; norm_num)).conc b () =
      if b then (R15TemporalHierarchy.updatedCounts c succeeded).alpha
      else (R15TemporalHierarchy.updatedCounts c succeeded).beta := by
  cases succeeded <;> cases b <;>
    simp [step, betaCountsToCensus, R15TemporalHierarchy.updatedCounts]

/-- Exact natural-count instance: R15's fresh (1,1) pair followed by success
has mean 2/3.  This differs from the click ledger's Beta(1/2,1/2), which gives
3/4; the carriers agree on the update shape, not on the chosen prior. -/
theorem r15_fresh_one_success_differs_from_click :
    let c := R15TemporalHierarchy.updatedCounts R15TemporalHierarchy.freshCounts true
    (c.alpha : ℚ) / (c.alpha + c.beta : ℚ) = 2 / 3 ∧
      PatternTheta.thetaOf PatternTheta.clickReading [true] = 3 / 4 := by
  norm_num [R15TemporalHierarchy.updatedCounts, R15TemporalHierarchy.freshCounts,
    PatternTheta.thetaOf, PatternTheta.clickReading,
    PatternTheta.successes, PatternTheta.failures]

#print axioms holes_roundtrip
#print axioms holes_positivity_iff
#print axioms holes_expectedValue_eq
#print axioms scanAccumulate_eq_step
#print axioms scanAccumulate_cell
#print axioms theta_positivity_iff
#print axioms thetaOf_eq_expectedValue
#print axioms click_beta_one_success
#print axioms click_census_one_success
#print axioms theta_attestation_is_dropped
#print axioms betaCounts_positivity_iff
#print axioms betaCounts_expectedValue
#print axioms betaCounts_update_cells
#print axioms betaCounts_update_eq_census_step
#print axioms r15_fresh_one_success_differs_from_click

end

end DarkTower.AIF.DirichletRelations
