import DarkTower.AIF.CascadeBuildSituatedOutcome
import DarkTower.AIF.Levels

/-!
# Joining a situated plan level to its action level

The two directions of this join deliberately use different parts of the plan
state.  The predicted outcome's **start** situation is handed down to start the
action run, while the action run's last-state estimate is read as evidence
about the plan state's **finish**.  Consequently this is not `Link.join`.

Friston et al. 2018 pass up the expected initial lower state
(`futon2/holes/labs/wm-contract/refs/friston2018deep.pdf.txt:411`, `:847`).
Passing up the last-state message, using it to read the finish, and retaining a
positive leak for every other finish are the War Machine's choices.
-/

namespace DarkTower.AIF.CascadeBuild

open DarkTower.AIF

/-- A positive reading of the reported end situation: exact agreement has
weight one and every other finish retains `leak` weight. -/
def softEndKernel [DecidableEq V] (leak : ℝ) (s : SituatedBuildState V I J X)
    (ω : Finset V) : ℝ :=
  if ω = s.finish then 1 else leak

/-- A positive leak makes every cell of the end-reading kernel positive. -/
theorem softEndKernel_pos [DecidableEq V] {leak : ℝ} (hleak : 0 < leak)
    (s : SituatedBuildState V I J X) (ω : Finset V) :
    0 < softEndKernel leak s ω := by
  simp only [softEndKernel]
  split_ifs <;> positivity

/-- The situated join hands down the outcome's start marginal and reads the
last-state message through the plan state's finish. -/
noncomputable def situatedJoin
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X]
    (leak : ℝ) (hleak : 0 < leak) :
    Join (SituatedOpenOutcome V I J) (Finset V)
      (SituatedBuildState V I J X) (Finset V) where
  descend := fun P _ σ => ∑ o, if o.1.1 = σ then P o else 0
  descend_nonneg := by
    intro P q hP hq σ
    exact Finset.sum_nonneg fun o _ => by
      split_ifs
      · exact hP o
      · exact le_rfl
  descend_sum := by
    intro P q hP hq
    calc
      (∑ σ, ∑ o, if o.1.1 = σ then P o else 0) =
          ∑ o, ∑ σ, if o.1.1 = σ then P o else 0 := Finset.sum_comm
      _ = ∑ o, P o := by
        apply Finset.sum_congr rfl
        intro o ho
        simp
      _ = 1 := hP
  up := id
  kernel := fun _ => softEndKernel leak
  kernel_nonneg := by
    intro A hA s ω
    exact (softEndKernel_pos hleak s ω).le

/-- A point prediction hands down exactly the point belief on its start. -/
theorem situatedJoin_descend_point
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X]
    (leak : ℝ) (hleak : 0 < leak) (o : SituatedOpenOutcome V I J)
    (σ : Finset V) :
    (situatedJoin (X := X) leak hleak).descend
        (fun o' => if o' = o then 1 else 0) (fun _ => 0) σ =
      if σ = o.1.1 then 1 else 0 := by
  classical
  change (∑ x, if x.1.1 = σ then if x = o then 1 else 0 else 0) = _
  have hsum :
      (∑ x, if x.1.1 = σ then if x = o then 1 else 0 else 0) =
        if o.1.1 = σ then (1 : ℝ) else 0 := by
    calc
      _ = if o.1.1 = σ then if o = o then (1 : ℝ) else 0 else 0 := by
        apply Finset.sum_eq_single o
        · intro x hx hxo
          simp [hxo]
        · simp
      _ = _ := by simp
  simpa [eq_comm] using hsum

/-- The positive leak prevents a diffuse nonnegative message from ruling out
any plan state under the paper's product-form soft likelihood. -/
theorem softLikelihood_softEndKernel_pos
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    {leak : ℝ} (hleak : 0 < leak)
    (s : SituatedBuildState V I J X) (ξ : Finset V → ℝ)
    (_hξ : ∀ ω, 0 ≤ ξ ω) :
    0 < softLikelihood (softEndKernel leak) ξ s := by
  unfold softLikelihood
  exact Finset.prod_pos fun ω _ =>
    Real.rpow_pos_of_pos (softEndKernel_pos hleak s ω) _

/-- A point last-state message gives likelihood one to a matching finish and
the leak weight to every other finish. -/
theorem softLikelihood_softEndKernel_point
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype X] [DecidableEq X]
    (leak : ℝ)
    (s : SituatedBuildState V I J X) (ω : Finset V) :
    softLikelihood (softEndKernel leak)
        (fun ω' => if ω' = ω then 1 else 0) s =
      if ω = s.finish then 1 else leak := by
  rw [softLikelihood_point]
  rfl

/-! ## A finite check -/

private def fixtureHidden : Hidden (Fin 2) Bool := (fun _ => false, false)
private def matchingFinish : SituatedBuildState Bool (Fin 2) (Fin 2) Bool :=
  (∅, {true}, (start, fixtureHidden))
private def otherFinish : SituatedBuildState Bool (Fin 2) (Fin 2) Bool :=
  (∅, {false}, (start, fixtureHidden))

example : softLikelihood (softEndKernel (1 / 10))
    (fun ω : Finset Bool => if ω = {true} then 1 else 0) matchingFinish = 1 := by
  rw [softLikelihood_softEndKernel_point]
  simp [matchingFinish, SituatedBuildState.finish]

example : softLikelihood (softEndKernel (1 / 10))
    (fun ω : Finset Bool => if ω = {true} then 1 else 0) otherFinish = 1 / 10 := by
  rw [softLikelihood_softEndKernel_point]
  simp [otherFinish, SituatedBuildState.finish]

example :
    softLikelihood (softEndKernel (1 / 10))
        (fun ω : Finset Bool => if ω = {true} then 1 else 0) matchingFinish /
      softLikelihood (softEndKernel (1 / 10))
        (fun ω : Finset Bool => if ω = {true} then 1 else 0) otherFinish = 10 := by
  rw [softLikelihood_softEndKernel_point, softLikelihood_softEndKernel_point]
  norm_num [matchingFinish, otherFinish, SituatedBuildState.finish]

end DarkTower.AIF.CascadeBuild
