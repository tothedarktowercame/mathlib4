import DarkTower.WarMachine.ClassModality
import DarkTower.WarMachine.HorizonEFEAtTokenSchedule
import DarkTower.WarMachine.HorizonEFEAtClassPreference

/-!
# Which expected-free-energy cost ranks which selection

Friston et al. 2017 define the policy quantity by “`G(π) = Σ_τ G(π,τ)`”
and decompose each `G(π,τ)` into expected cost (risk against `P(o_τ)`) plus
expected ambiguity (`refs/friston2017.txt:475-501`).  Thus each term scores one
outcome variable against its preference.

Parr et al. 2022 say that separating outcomes into modalities means “there
will be a separate A tensor for each modality” (`refs/parr2022.txt:6532-6543`),
and that for `C`, “superscripts and curly brackets pertain to the outcome
modalities”; its rows correspond to those of the associated `A`
(`refs/parr2022.txt:13534-13541`).  This licenses a sum over genuinely separate
outcome modalities, each with its own likelihood tensor and preference.

Here the class outcome is instead obtained by pushing the token outcome through
`ClassModality.classModel M K`: `rolloutState_classModel` leaves the state
rollout unchanged, and `predictedOutcome_classModel` composes the token outcome
row with `K`.  It therefore has no likelihood tensor independent of the token
one; it is a coarser reading of the same outcome variable, not a second
modality in Parr's sense.  The sources do not discuss summaries of a modality.
The reading adopted by this stack is consequently that each choice is ranked
by Friston's single-outcome `G` at the outcome variable over which that choice
is made: per-problem selection uses the token schedule, while joint selection
uses the pushed-forward class schedule.  The two costs are not added.
-/

namespace DarkTower.WarMachine.RankedCostBySelection

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.ClassModality
open DarkTower.WarMachine.CTauClassPreference
open DarkTower.WarMachine.TokenPreference
open DarkTower.WarMachine.TokenPreferenceSchedule
open DarkTower.WarMachine.HorizonEFEAtTokenSchedule
open scoped Classical

noncomputable section

variable {S V U : Type*} [Fintype S] [DecidableEq S]
  [Fintype V] [DecidableEq V]

/-- The level at which candidates are selected: within one problem, or jointly
across problems. -/
inductive Selection
  | perProblem
  | joint
  deriving DecidableEq, Repr

/-- The expected-free-energy cost appropriate to the selection being ranked.
Per-problem selection uses the token preference schedule.  Joint selection
uses the class-model pushforward at the supplied class preference schedule. -/
def rankedCost (M : ForwardModel S (Finset V) U)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (K : ProbabilityKernel (Finset V) EndingClass)
    (classPreference : ℕ → EndingClass → ℝ)
    (spec : PreferenceSpec V) (placement : Placement) : Selection → EReal
  | .perProblem => horizonEFEAtTokenSchedule M hT π spec placement
  | .joint => horizonEFE (classModel M K) hT π classPreference

/-- Per-problem ranking is exactly token-schedule horizon EFE. -/
theorem rankedCost_perProblem (M : ForwardModel S (Finset V) U)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (K : ProbabilityKernel (Finset V) EndingClass)
    (classPreference : ℕ → EndingClass → ℝ)
    (spec : PreferenceSpec V) (placement : Placement) :
    rankedCost M hT π K classPreference spec placement .perProblem =
      horizonEFEAtTokenSchedule M hT π spec placement := rfl

/-- Joint ranking is exactly horizon EFE for the pushed-forward class model at
the supplied class preference schedule. -/
theorem rankedCost_joint (M : ForwardModel S (Finset V) U)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (K : ProbabilityKernel (Finset V) EndingClass)
    (classPreference : ℕ → EndingClass → ℝ)
    (spec : PreferenceSpec V) (placement : Placement) :
    rankedCost M hT π K classPreference spec placement .joint =
      horizonEFE (classModel M K) hT π classPreference := rfl

/-- Per-problem ranking does not inspect either the class kernel or the class
preference schedule. -/
theorem rankedCost_perProblem_ignores_class
    (M : ForwardModel S (Finset V) U)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (K₁ K₂ : ProbabilityKernel (Finset V) EndingClass)
    (classPreference₁ classPreference₂ : ℕ → EndingClass → ℝ)
    (spec : PreferenceSpec V) (placement : Placement) :
    rankedCost M hT π K₁ classPreference₁ spec placement .perProblem =
      rankedCost M hT π K₂ classPreference₂ spec placement .perProblem := rfl

/-- Joint ranking does not inspect either the token preference specification
or its placement along the horizon. -/
theorem rankedCost_joint_ignores_tokenPreference
    (M : ForwardModel S (Finset V) U)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (K : ProbabilityKernel (Finset V) EndingClass)
    (classPreference : ℕ → EndingClass → ℝ)
    (spec₁ spec₂ : PreferenceSpec V) (placement₁ placement₂ : Placement) :
    rankedCost M hT π K classPreference spec₁ placement₁ .joint =
      rankedCost M hT π K classPreference spec₂ placement₂ .joint := rfl

#print axioms Selection
#print axioms rankedCost
#print axioms rankedCost_perProblem
#print axioms rankedCost_joint
#print axioms rankedCost_perProblem_ignores_class
#print axioms rankedCost_joint_ignores_tokenPreference

end

end DarkTower.WarMachine.RankedCostBySelection
