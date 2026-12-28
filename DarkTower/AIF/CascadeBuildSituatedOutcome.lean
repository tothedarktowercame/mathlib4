import DarkTower.AIF.CascadeBuildSituatedState
import DarkTower.AIF.CascadeBuildOpen

/-!
# Situated cascade-build outcomes

The outcome exposes the start situation because that is what is handed down
to the action run, together with the current partial cascade.  The finish
stays latent and is inferred only from what the action run passes upward.
This separation is the War Machine's choice; see
`CascadeBuildSituatedState` for the boundary with the deep-model literature.
-/

namespace DarkTower.AIF.CascadeBuild

open DarkTower.AIF

/-- The action run's start situation and the partial cascade it may use. -/
abbrev SituatedSnapshot (V I J : Type) := Finset V × Partial I J

/-- Situated snapshot, fit verdict, and review verdict.  There is deliberately
no finish field. -/
abbrev SituatedOpenOutcome (V I J : Type) :=
  SituatedSnapshot V I J × Option Verdict × Option Verdict

namespace Readers

variable {V I J E X : Type} [Fintype E] (Rd : Readers I J E X)

/-- The situated open likelihood: start and partial cascade are deterministic;
fit and review retain the existing reader likelihoods on the underlying build
state. -/
def situatedOpenA [DecidableEq V] [DecidableEq I] [DecidableEq J]
    (s : SituatedBuildState V I J X) (o : SituatedOpenOutcome V I J) : ℝ :=
  (if o.1 = (s.start, s.build.1) then 1 else 0) *
    Rd.fitA s.build o.2.1 * Rd.reviewA s.build o.2.2

/-- The situated open likelihood is nonnegative. -/
theorem situatedOpenA_nonneg [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : SituatedBuildState V I J X) (o : SituatedOpenOutcome V I J) :
    0 ≤ Rd.situatedOpenA s o := by
  exact mul_nonneg
    (mul_nonneg (by split_ifs <;> norm_num)
      (Rd.modal.A_nonneg .fit s.build o.2.1))
    (Rd.modal.A_nonneg .review s.build o.2.2)

/-- Positive likelihood identifies exactly the start and partial cascade
exposed by the outcome. -/
theorem situatedOpenA_snapshot_of_pos [DecidableEq V] [DecidableEq I]
    [DecidableEq J] {s : SituatedBuildState V I J X}
    {o : SituatedOpenOutcome V I J} (h : 0 < Rd.situatedOpenA s o) :
    o.1 = (s.start, s.build.1) := by
  by_contra hn
  simp [situatedOpenA, hn] at h

/-- The situated open likelihood is normalized at every state. -/
theorem situatedOpenA_sum [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : SituatedBuildState V I J X) :
    ∑ o : SituatedOpenOutcome V I J, Rd.situatedOpenA s o = 1 := by
  classical
  have hf : ∑ v, Rd.fitA s.build v = 1 := Rd.modal.A_sum .fit s.build
  have hr : ∑ v, Rd.reviewA s.build v = 1 := Rd.modal.A_sum .review s.build
  have hprod : ∑ x : Option Verdict × Option Verdict,
      Rd.fitA s.build x.1 * Rd.reviewA s.build x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [hr]
    simpa using hf
  rw [Fintype.sum_prod_type]
  simp [situatedOpenA, hprod]

/-- Changing only the latent finish does not change any situated open
likelihood. -/
theorem situatedOpenA_finish_irrelevant [DecidableEq V] [DecidableEq I]
    [DecidableEq J] (s s' : SituatedBuildState V I J X)
    (hstart : s.start = s'.start) (hbuild : s.build = s'.build)
    (o : SituatedOpenOutcome V I J) :
    Rd.situatedOpenA s o = Rd.situatedOpenA s' o := by
  simp only [situatedOpenA]
  rw [hstart, hbuild]

/-! ## A concrete finite fixture -/

/-- Uniform readers for the situated-outcome tests.  This is only a fixture. -/
noncomputable def situatedReadersFixture : Readers (Fin 2) (Fin 2) Unit Bool where
  reader := fun _ _ _ => 1 / 3
  reader_nonneg := fun _ _ _ => by norm_num
  reader_sum := fun _ _ => by
    rw [Finset.sum_const, Finset.card_univ]
    have hc : Fintype.card Verdict = 3 := by decide
    norm_num [hc]
  ran := fun _ _ _ _ => 1
  ran_nonneg := fun _ _ _ _ => by norm_num
  ran_sum := fun _ _ _ => by simp
  review := fun _ _ _ _ => 1 / 3
  review_nonneg := fun _ _ _ _ => by norm_num
  review_sum := fun _ _ _ => by
    rw [Finset.sum_const, Finset.card_univ]
    have hc : Fintype.card Verdict = 3 := by decide
    norm_num [hc]

private def outcomeFixtureHidden : Hidden (Fin 2) Bool := (fun _ => false, false)
private def outcomeFixtureState : SituatedBuildState Bool (Fin 2) (Fin 2) Bool :=
  (∅, {true}, (start, outcomeFixtureHidden))
private def outcomeFixture : SituatedOpenOutcome Bool (Fin 2) (Fin 2) :=
  ((∅, start), none, none)
private def wrongStartOutcomeFixture : SituatedOpenOutcome Bool (Fin 2) (Fin 2) :=
  (({false}, start), none, none)

example : situatedReadersFixture.situatedOpenA
    outcomeFixtureState outcomeFixture = 1 := by
  simp [situatedOpenA, outcomeFixtureState,
    outcomeFixture, outcomeFixtureHidden, fitA, reviewA,
    SituatedBuildState.start, SituatedBuildState.build, start, noneDueMass]

example : situatedReadersFixture.situatedOpenA
    outcomeFixtureState wrongStartOutcomeFixture = 0 := by
  simp [situatedOpenA, outcomeFixtureState, wrongStartOutcomeFixture,
    outcomeFixtureHidden, SituatedBuildState.start, SituatedBuildState.build]

#print axioms situatedOpenA_nonneg
#print axioms situatedOpenA_sum
#print axioms situatedOpenA_snapshot_of_pos
#print axioms situatedOpenA_finish_irrelevant

end Readers
end DarkTower.AIF.CascadeBuild
