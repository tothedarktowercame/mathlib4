import DarkTower.WarMachine.PolicyHorizon
import DarkTower.WarMachine.TokenPreferenceSchedule

/-!
**RETIRED 2026-12-07 — about code no click runs.** The token
terminal/every-step scheduler is not called by class-emission comparison. No
statement replaces it. Kept because other modules use it.

# Horizon expected free energy at the token preference schedule

Friston et al. 2017 index preferences by future time,
`U_τ = ln P(o_τ)` (`refs/friston2017.txt:288-290`), and define policy expected
free energy as `G(π) = Σ_τ G(π,τ)` (the line cited in
`PolicyHorizon.lean`, `refs/friston2017.txt:483-500`).  Da Costa et al. 2020
write the outcome-risk term as `(A s^π_τ) · (log (A s^π_τ) − log C)` (eq. 44,
`refs/dacosta2020.txt:1418-1423`).

This module is the token-side sibling of
`HorizonEFEAtClassPreference.lean`: it feeds the per-step token preference
schedule of `TokenPreferenceSchedule.lean` to `PolicyHorizon.horizonEFE`, with
the schedule's `horizon` field set to the policy depth `T`.  Nothing elsewhere
in Lean ties the schedule's `horizon` to the depth of `horizonEFE`; the
definition `tokenSchedule` below is that tie.

The papers do not fix the placement of the weighted preference along the
horizon.  Lean likewise chooses no placement: `Placement` stays a parameter of
every definition and theorem here.  A default, if any, is the registry's
(`:preference-schedule` records `everyStep` as default and the placement
question as `:open`), not this module's.

The carrier is `ForwardModel S (Finset V) U`: outcomes are token sets, as in
`Proof2/CostAtTokenSchedule.lean`.
-/

namespace DarkTower.WarMachine.HorizonEFEAtTokenSchedule

open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.TokenPreference
open DarkTower.WarMachine.TokenPreferenceSchedule
open scoped Classical

noncomputable section

variable {S V U : Type*} [Fintype S] [DecidableEq S] [Fintype V] [DecidableEq V]

/-- The token preference schedule whose horizon IS the policy depth `T`:
step `τ` reads the member of `⟨spec, T, placement⟩`. -/
def tokenSchedule (spec : PreferenceSpec V) (placement : Placement) (T : ℕ) :
    ℕ → Finset V → ℝ :=
  fun τ => tokenPreferenceMember ⟨spec, T, placement⟩ τ

/-- Horizon expected free energy whose preference is the token schedule at the
same depth `T`. -/
def horizonEFEAtTokenSchedule (M : ForwardModel S (Finset V) U)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (spec : PreferenceSpec V) (placement : Placement) : EReal :=
  PolicyHorizon.horizonEFE M hT π (tokenSchedule spec placement T)

/-- The wrapper is definitionally the token schedule supplied to horizon EFE:
the sum over `i : Fin T` of `stepTerm … (i.val + 1)` against the schedule. -/
theorem horizonEFEAtTokenSchedule_eq (M : ForwardModel S (Finset V) U)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (spec : PreferenceSpec V) (placement : Placement) :
    horizonEFEAtTokenSchedule M hT π spec placement =
      ∑ i : Fin T, stepTerm M (policySeq hT π) (i.val + 1)
        (tokenSchedule spec placement T) := rfl

/-- At `τ = T` both placements give the weighted preference. -/
theorem tokenSchedule_terminal (spec : PreferenceSpec V) (placement : Placement)
    (T : ℕ) (o : Finset V) :
    tokenSchedule spec placement T T o = spec.preference o := by
  cases placement <;> simp [tokenSchedule, tokenPreferenceMember]

/-- Before `T` under `.terminal`, the schedule is the waiting member. -/
theorem tokenSchedule_before (spec : PreferenceSpec V) {T τ : ℕ} (h : τ ≠ T)
    (o : Finset V) :
    tokenSchedule spec .terminal T τ o = waitingMember spec o := by
  simp [tokenSchedule, tokenPreferenceMember, h]

/-- Under `.everyStep`, the schedule is the weighted preference at every `τ`. -/
theorem tokenSchedule_everyStep (spec : PreferenceSpec V) (T τ : ℕ)
    (o : Finset V) :
    tokenSchedule spec .everyStep T τ o = spec.preference o := by
  simp [tokenSchedule, tokenPreferenceMember]

/-- Under `.everyStep` the horizon value is `horizonEFE` at the constant
schedule `fun _ => spec.preference`. -/
theorem horizonEFEAtTokenSchedule_everyStep (M : ForwardModel S (Finset V) U)
    {T : ℕ} (hT : 0 < T) (π : Fin T → U) (spec : PreferenceSpec V) :
    horizonEFEAtTokenSchedule M hT π spec .everyStep =
      PolicyHorizon.horizonEFE M hT π (fun _ => spec.preference) := by
  have hs : tokenSchedule spec .everyStep T = fun _ => spec.preference := by
    funext τ o
    exact tokenSchedule_everyStep spec T τ o
  unfold horizonEFEAtTokenSchedule
  rw [hs]

/-- Under `.terminal` the horizon value splits into the pre-terminal terms,
each against the waiting member, and the last term, against the weighted
preference.  Unlike the class-side collapse
(`HorizonEFEAtClassPreference.horizonEFEAtClassPreference_collapse`), the
pre-terminal terms are NOT claimed to vanish: the waiting member is uniform
over outcomes not ruled zero, not a point mass, so its risk against a general
predicted row is not zero. -/
theorem horizonEFEAtTokenSchedule_terminal_split
    (M : ForwardModel S (Finset V) U) {T : ℕ} (hT : 0 < T) (π : Fin T → U)
    (spec : PreferenceSpec V) :
    horizonEFEAtTokenSchedule M hT π spec .terminal =
      (∑ i : Fin (T - 1), stepTerm M (policySeq hT π) (i.val + 1)
          (fun _ => waitingMember spec)) +
        stepTerm M (policySeq hT π) T (fun _ => spec.preference) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hT)
  rw [Nat.add_one_sub_one]
  unfold horizonEFEAtTokenSchedule PolicyHorizon.horizonEFE
  rw [Fin.sum_univ_castSucc]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hne : i.val + 1 ≠ n + 1 := by
      have := i.isLt
      omega
    have h1 : tokenSchedule spec .terminal (n + 1) (i.val + 1) =
        waitingMember spec := by
      funext o
      exact tokenSchedule_before spec hne o
    simp only [stepTerm, Fin.val_castSucc, h1]
  · have h2 : tokenSchedule spec .terminal (n + 1) (n + 1) = spec.preference := by
      funext o
      exact tokenSchedule_terminal spec .terminal (n + 1) o
    simp only [Fin.val_last, stepTerm, h2]

#print axioms tokenSchedule
#print axioms horizonEFEAtTokenSchedule
#print axioms horizonEFEAtTokenSchedule_eq
#print axioms tokenSchedule_terminal
#print axioms tokenSchedule_before
#print axioms tokenSchedule_everyStep
#print axioms horizonEFEAtTokenSchedule_everyStep
#print axioms horizonEFEAtTokenSchedule_terminal_split

end

end DarkTower.WarMachine.HorizonEFEAtTokenSchedule
