import DarkTower.WarMachine.Proof2.ActionAtCandidate
import DarkTower.WarMachine.Proof2.ClosedLoopAtMachine

/-!
# Candidate step data from an evidence ledger

Parr et al. 2022 describes inference over alternative policies
(`refs/parr2022.txt:12477-12483`) and gives each time point a belief about the
state conditional on pursuing a policy (`refs/parr2022.txt:12528-12540`).  The
ledger below therefore retains separate evidence and a candidate action for
each policy at every epoch.

The ledger is read in its recorded order and is not replayed under a later
model.  Keeping recorded history unreplayed is this stack's rule, not a claim
of the cited literature.  The counted likelihood and candidate transition are
installed later by `machineStepRecord`; they are not copied into this data.
-/

namespace DarkTower.WarMachine.Proof2.StepDataFromHistory

open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.Proof2.CascadePolicySet (PolicyKey)
open DarkTower.WarMachine.Proof2.ClosedLoopAtMachine
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtMachine
open DarkTower.WarMachine.Proof2.PrefixFreeEnergyAtCandidate
open DarkTower.WarMachine.Proof2.ActionAtCandidate

noncomputable section

variable {M P V U : Type*} [DecidableEq M] [DecidableEq P]
  [Fintype V] [DecidableEq V]

/-- Read one policy's candidate action and recorded evidence from every ledger
epoch, preserving ledger order.  `encodedEvidence` supplies the common record
fields; the paired action is retained separately because it cannot be recovered
from an arbitrary transition function stored in the evidence. -/
def machineStepDataFromHistory
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (π : PolicyKey M P) : List (MachineStepData M P V U) :=
  history.map fun epoch =>
    let up := epoch π
    let s := encodedEvidence up.2
    { policy := s.policy
      occurrence := s.occurrence
      supply := s.supply
      u := up.1
      o := s.o
      sPrev := s.sPrev
      q := s.q }

@[simp] theorem machineStepDataFromHistory_nil (π : PolicyKey M P) :
    machineStepDataFromHistory ([] :
      List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V))) π = [] := rfl

@[simp] theorem machineStepDataFromHistory_cons
    (e : PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V))
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (π : PolicyKey M P) :
    machineStepDataFromHistory (e :: history) π =
      (let up := e π
       let s := encodedEvidence up.2
       { policy := s.policy
         occurrence := s.occurrence
         supply := s.supply
         u := up.1
         o := s.o
         sPrev := s.sPrev
         q := s.q }) :: machineStepDataFromHistory history π := rfl

@[simp] theorem machineStepDataFromHistory_length
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V)))
    (π : PolicyKey M P) :
    (machineStepDataFromHistory history π).length = history.length := by
  simp [machineStepDataFromHistory]

/-- Even with exactly the same admitted evidence, pairing it with `false` and
with `true` gives different one-row histories.  Thus the candidate action is
substantive ledger data and cannot be reconstructed from `PolicyEpoch` alone. -/
theorem storedAction_badCase :
    let key : PolicyKey Unit Unit := ⟨(), [], []⟩
    let step : Step Unit Unit (Finset Unit) (Finset Unit) :=
      { policy := key
        occurrence := ("epoch", "one")
        supply := .measured 0 0
        o := ∅
        A := fun _ _ => 0
        B := fun _ _ => 0
        sPrev := fun _ => 0
        q := fun _ => 0 }
    let evidence : PolicyEpoch Unit Unit (Finset Unit) (Finset Unit) :=
      .admitted step
    machineStepDataFromHistory [fun _ => (false, evidence)] key ≠
      machineStepDataFromHistory [fun _ => (true, evidence)] key := by
  dsimp
  intro h
  have hu := congrArg (fun rows => (rows.head?).map MachineStepData.u) h
  simp at hu

/-- At ledger-derived data, `candidateF` is definitionally the prefix
calculation over the ledger rows after `machineStepRecord` installs the counted
likelihood and candidate transition. -/
theorem candidateF_machineStepDataFromHistory
    {κ ι : Type*} [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (k : CountedKernel V) (patternsOf : U → ι → InterpretedPattern V)
    (history : List (PolicyKey M P → U × PolicyEpoch M P (Finset V) (Finset V))) :
    candidateF k patternsOf (fun π => machineStepDataFromHistory history π) =
      fun π =>
        match prefixF π
            ((machineStepDataFromHistory history π).map (machineStepRecord k patternsOf)) with
        | .ok f => f
        | .error _ => ⊤ := rfl

end

#print axioms machineStepDataFromHistory
#print axioms machineStepDataFromHistory_nil
#print axioms machineStepDataFromHistory_cons
#print axioms machineStepDataFromHistory_length
#print axioms storedAction_badCase
#print axioms candidateF_machineStepDataFromHistory

end DarkTower.WarMachine.Proof2.StepDataFromHistory
