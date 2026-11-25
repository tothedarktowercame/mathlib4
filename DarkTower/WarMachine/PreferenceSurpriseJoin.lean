import DarkTower.WarMachine.PreferenceSurprise

/-!
# Co-applied patterns: the surprise of preferences for a join

Cascades are joins, not chains (`CascadeCoApplyG`: co-application over the containment order;
`join3_co_differs_from_list`). Joe, 2026-11-25: "our cascades are not simple linear chains, and I
don't think we need 2 clicks to achieve complex objectives." So the case that matters is two
patterns co-applied in one click to one pick, each establishing its own clause of the want, both
reading the same task state.

Given the shared state, the two patterns act independently (each fires on its own guard with its
own reliability), so the clauses are conditionally independent given the state: the shared state is
their common cause.

* `joinSurprise p e₁ e₂ := −log ∑ₓ p(x) · e₁(x) · e₂(x)`, where `eᵢ(x)` is the expected preference of
  clause `i` when the state is `x`.
* `join_known_state`: when the state is known (the click's facts), the join's surprise is the sum of
  the two patterns' surprises at that state. The join composes pattern by pattern.
* `join_meets_both_in_one_click`: on a pick that satisfies both guards, co-applying
  what-others-wait-on-first and serves-a-way meets both clauses in one click (surprise 0 with θ = 1).
  The 11-23 picks did not satisfy both guards; a pick that does is a single-click solution.
* Control, `uncertain_state_does_not_split`: if the state itself is uncertain (half the time both
  guards hold, half the time neither), the join's surprise is not the sum of the two surprises; the
  common cause couples the clauses, and the causal model has to carry that dependence.
-/

namespace DarkTower.WarMachine.PreferenceSurpriseJoin

open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.CascadeEFE
open DarkTower.WarMachine.PreferenceSurprise

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The surprise of a two-clause preference for a join reading a shared state. -/
def joinSurprise (p : ProbabilityKernel Unit X) (e₁ e₂ : X → ℝ) : ℝ :=
  - Real.log (∑ x, p.mass () x * (e₁ x * e₂ x))

/-- One pattern's surprise on the same state. -/
def partSurprise (p : ProbabilityKernel Unit X) (e : X → ℝ) : ℝ :=
  - Real.log (∑ x, p.mass () x * e x)

/-- **A join on a known state composes:** surprises add. -/
theorem join_known_state (x : X) (e₁ e₂ : X → ℝ) (h₁ : 0 < e₁ x) (h₂ : 0 < e₂ x) :
    joinSurprise (point x) e₁ e₂ = partSurprise (point x) e₁ + partSurprise (point x) e₂ := by
  unfold joinSurprise partSurprise
  rw [sum_point, sum_point, sum_point, Real.log_mul h₁.ne' h₂.ne']
  ring

/-! ## One click, both clauses -/

/-- A pick's guard facts. -/
structure Pick where
  ready : Bool
  unblocks : Bool
  placedWork : Bool
  deriving DecidableEq, Fintype

/-- Expected preference of a clause: met (preference 1) if its pattern fires, else `ε`. With θ = 1
a pattern fires exactly when its guard holds. -/
def clauseE (ε : ℝ) (guard : Pick → Bool) : Pick → ℝ := fun x => if guard x then 1 else ε

/-- what-others-wait-on-first's guard; serves-a-way's guard (the non-work-placement fact is false
throughout, so it is omitted). -/
def waGuard (x : Pick) : Bool := x.ready && x.unblocks
def swGuard (x : Pick) : Bool := x.ready && x.placedWork

theorem join_meets_both_in_one_click (ε : ℝ) :
    joinSurprise (point ⟨true, true, true⟩) (clauseE ε waGuard) (clauseE ε swGuard) = 0 := by
  unfold joinSurprise
  rw [sum_point]
  simp [clauseE, waGuard, swGuard]

/-- The 11-23 picks: each satisfies one guard only, so the join meets one clause. -/
theorem tie_picks_meet_one (ε : ℝ) :
    joinSurprise (point ⟨true, true, false⟩) (clauseE ε waGuard) (clauseE ε swGuard) =
      - Real.log ε ∧
    joinSurprise (point ⟨true, false, true⟩) (clauseE ε waGuard) (clauseE ε swGuard) =
      - Real.log ε := by
  constructor <;> (unfold joinSurprise; rw [sum_point]; simp [clauseE, waGuard, swGuard])

/-! ## Control: an uncertain shared state couples the clauses -/

/-- Half on a pick with both guards, half on a pick with neither. -/
def bothOrNeither : ProbabilityKernel Unit Pick :=
  finiteKernel (fun _ x => if x = ⟨true, true, true⟩ ∨ x = ⟨false, false, false⟩ then 1 / 2 else 0)
    (by intro _ x; split_ifs <;> norm_num)
    (by
      intro _
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
      have : (Finset.univ.filter (fun x : Pick =>
          x = ⟨true, true, true⟩ ∨ x = ⟨false, false, false⟩)).card = 2 := by decide
      rw [this]; norm_num)

theorem uncertain_state_does_not_split :
    joinSurprise bothOrNeither (clauseE (1 / 2) waGuard) (clauseE (1 / 2) swGuard) ≠
      partSurprise bothOrNeither (clauseE (1 / 2) waGuard) +
        partSurprise bothOrNeither (clauseE (1 / 2) swGuard) := by
  have hs : ∀ f : Pick → ℝ, ∑ x, bothOrNeither.mass () x * f x =
      (1 / 2) * f ⟨true, true, true⟩ + (1 / 2) * f ⟨false, false, false⟩ := by
    intro f
    simp only [bothOrNeither, finiteKernel]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : Pick => x = ⟨true, true, true⟩ ∨ x = ⟨false, false, false⟩)]
    have hz : ∑ x ∈ Finset.univ.filter (fun x : Pick =>
        ¬ (x = ⟨true, true, true⟩ ∨ x = ⟨false, false, false⟩)),
        (if x = ⟨true, true, true⟩ ∨ x = ⟨false, false, false⟩ then (1 / 2 : ℝ) else 0) * f x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      rw [Finset.mem_filter] at hx; rw [if_neg hx.2, zero_mul]
    rw [hz, add_zero]
    have hf : Finset.univ.filter (fun x : Pick =>
        x = ⟨true, true, true⟩ ∨ x = ⟨false, false, false⟩) =
        {⟨true, true, true⟩, ⟨false, false, false⟩} := by decide
    rw [hf, Finset.sum_pair (by decide)]
    simp
  unfold joinSurprise partSurprise
  rw [hs, hs, hs]
  simp only [clauseE, waGuard, swGuard]
  norm_num
  intro h
  have h' : Real.log (5 / 8) = Real.log ((3 / 4) * (3 / 4)) := by
    rw [Real.log_mul (by norm_num) (by norm_num)]; linarith
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 5 / 8))
    (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 3 / 4 * (3 / 4))) h'
  norm_num at this

end
end DarkTower.WarMachine.PreferenceSurpriseJoin
