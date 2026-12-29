import DarkTower.AIF.CascadeBuildGeneratedEnd

namespace DarkTower.AIF.CascadeBuild

open PolicyRollout
open scoped Classical
variable {V I J O : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] {T : ℕ}

/-- The generated habit masks the uniform habit. Its surviving weights still need normalization. -/
noncomputable def generatedWeights (sq : I → DoubleSquare V) (p : Partial I J)
    (s : Finset V) (π : Policy (Finset I) T) : ℝ :=
  let E := generatedUnitHabit sq (Habit.uniform (Policy (Finset I) T)) s p.squares
  E.weight π / ∑ ρ, E.weight ρ

theorem generatedWeights_nonneg (sq : I → DoubleSquare V) (p : Partial I J)
    (s : Finset V) (π : Policy (Finset I) T) : 0 ≤ generatedWeights sq p s π := by
  unfold generatedWeights
  exact div_nonneg (Habit.nonneg _ _) (Finset.sum_nonneg fun _ _ => Habit.nonneg _ _)

theorem generatedWeights_sum (sq : I → DoubleSquare V) (p : Partial I J)
    (s : Finset V) : ∑ π : Policy (Finset I) T, generatedWeights sq p s π = 1 := by
  let E := generatedUnitHabit sq (Habit.uniform (Policy (Finset I) T)) s p.squares
  have pos : 0 < ∑ π, E.weight π := by
    refine Finset.sum_pos' (fun π _ => E.nonneg π) ⟨fun _ => ∅, Finset.mem_univ _, ?_⟩
    simp [E, generatedUnitHabit, generatesUnits_empty, Habit.uniform]
  change ∑ π, E.weight π / (∑ ρ, E.weight ρ) = 1
  rw [← Finset.sum_div, div_self pos.ne']

theorem generatedWeights_support (sq : I → DoubleSquare V) (p : Partial I J)
    (s : Finset V) (π : Policy (Finset I) T) (h : 0 < generatedWeights sq p s π) :
    GeneratesUnits sq s p.squares π := by
  by_contra hn
  simp [generatedWeights, generatedUnitHabit, hn] at h

noncomputable def habitEnd (sq : I → DoubleSquare V) (hT : 0 < T)
    (M : Finset V → ForwardModel (Finset V) O (Finset I)) : EndPrediction V I J :=
  mixEnd hT M (generatedWeights sq) (generatedWeights_nonneg sq) (generatedWeights_sum sq)

theorem habitEnd_generated (sq : I → DoubleSquare V) (hT : 0 < T)
    (M : Finset V → ForwardModel (Finset V) O (Finset I))
    (hstart : ∀ s t, (M s).q₀ t = if t = s then 1 else 0)
    (hstep : ∀ s, (M s).B = cascadeStep sq) :
    GeneratedEnd sq hT M (generatedWeights (J := J) sq) (habitEnd sq hT M) :=
  mixEnd_generated sq hT M _ hstart hstep (generatedWeights_nonneg sq)
    (generatedWeights_sum sq) (generatedWeights_support sq)

namespace CertainSquare
def sq (_ : Unit) : DoubleSquare Unit :=
  ⟨∅, ∅, ∅, {()}, ∅, 1, zero_le_one, le_rfl⟩

def built : Partial Unit Unit := step (.addSquare ()) start

theorem cascade : IsCascade sq ∅ built.squares where
  oneMaker := fun a _ b _ h => (h (Subsingleton.elim a b)).elim
  acyclic := fun _ => Cascade.CoApplicationKernel.not_reach_of_empty
    (fun a b h => h.1 (Subsingleton.elim a b))
  supplied := fun _ _ => by simp [sq, DoubleSquare.needs]
  connected := fun a _ b _ => by rw [Subsingleton.elim a b]

noncomputable def model (s : Finset Unit) : ForwardModel (Finset Unit) Unit (Finset Unit) :=
  squareModel sq (fun _ _ => 1) (fun _ _ => zero_le_one) (by simp)
    (fun t => if t = s then 1 else 0) (by intro t; split_ifs <;> norm_num) (by simp)

noncomputable def prediction : EndPrediction Unit Unit Unit :=
  habitEnd sq (by decide : 0 < 1) model

theorem generated : GeneratedEnd sq (by decide : 0 < 1) model (generatedWeights sq) prediction :=
  habitEnd_generated sq _ model (fun _ _ => rfl) (fun _ => rfl)

def noop : Policy (Finset Unit) 1 := fun _ => ∅
def fire : Policy (Finset Unit) 1 := fun _ => {()}

theorem enabled : actionsNow sq {()} ∅ = {()} := by
  ext i
  cases i
  simp [actionsNow, Cascade.CoApplicationKernel.enabledFrontier, memberPattern, sq,
    Cascade.CascadeTransition.guard, DoubleSquare.applied, DoubleSquare.needs,
    Cascade.CoApplicationKernel.not_reach_of_empty
      (r := cascadeOrder sq {()}) (fun a b h => h.1 (Subsingleton.elim a b))]

theorem permitted : GeneratesUnits sq ∅ built.squares fire where
  member := fun _ => Finset.Subset.rfl
  once := fun _ _ => Or.inr (Subsingleton.elim _ _)
  supplied := fun _ => by simp [unitNeed, fire, sq, DoubleSquare.needs]
  enabled := fun k => by
    fin_cases k
    simpa [unitAvailable, fire] using enabled

theorem policies : (Finset.univ : Finset (Policy (Finset Unit) 1)) = {noop, fire} := by
  ext π
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  by_cases h : () ∈ π 0
  · right
    funext k
    fin_cases k
    ext x
    cases x
    simpa [fire] using h
  · left
    funext k
    fin_cases k
    ext x
    cases x
    simpa [noop] using h

theorem row (p : Partial Unit Unit) (f : Finset Unit) :
    prediction.mass p ∅ f =
      (generatedWeights sq p ∅ noop * (if f = ∅ then 1 else 0) +
       generatedWeights sq p ∅ fire * (if f = {()} then 1 else 0)) := by
  rw [generated.2.2.2.2.2, policies, Finset.sum_pair (by simp [noop, fire, funext_iff])]
  simp [rolloutState_succ, rolloutState_zero, model, squareModel, noop, fire, policySeq,
    cascadeStep_of_none sq ∅ (s := ∅) (Finset.Subset.antisymm
      (actionsNow_subset sq ∅ ∅) (Finset.empty_subset _)),
    cascadeStep_of_single sq {()} enabled, Cascade.CascadeTransition.patternKernel,
    DoubleSquare.applied, sq]

theorem empty_refuses_fire : ¬ GeneratesUnits sq ∅ (start (ι := Unit) (J := Unit)).squares fire := by
  intro h
  simpa [fire, start] using h.member 0

theorem weights :
    generatedWeights sq built ∅ noop = 1 / 2 ∧ generatedWeights sq built ∅ fire = 1 / 2 ∧
    generatedWeights sq (start (J := Unit)) ∅ noop = 1 ∧
    generatedWeights sq (start (J := Unit)) ∅ fire = 0 := by
  have ne : noop ≠ fire := by simp [noop, fire, funext_iff]
  have hn (p : Partial Unit Unit) : GeneratesUnits sq ∅ p.squares noop :=
    generatesUnits_empty sq ∅ p.squares
  norm_num [generatedWeights, generatedUnitHabit, Habit.uniform, policies,
    Finset.sum_pair ne, hn, permitted, empty_refuses_fire]

theorem rows (f : Finset Unit) :
    prediction.mass start ∅ f = (if f = ∅ then 1 else 0) ∧ prediction.mass built ∅ f = 1 / 2 := by
  rw [row, row, weights.1, weights.2.1, weights.2.2.1, weights.2.2.2]
  by_cases h : () ∈ f
  · have hf : f = {()} := by ext x; cases x; simpa using h
    norm_num [hf]
  · have hf : f = ∅ := by ext x; cases x; simpa using h
    norm_num [hf]

theorem different :
    prediction.mass start ∅ ∅ = 1 ∧ prediction.mass built ∅ {()} = 1 / 2 ∧
    0 < prediction.mass built ∅ {()} ∧ prediction.mass start ∅ ≠ prediction.mass built ∅ := by
  refine ⟨by simp [(rows ∅).1], (rows {()}).2, by rw [(rows {()}).2]; norm_num, ?_⟩
  intro h
  have eq := congrFun h {()}
  norm_num [(rows {()}).1, (rows {()}).2] at eq

end CertainSquare
end DarkTower.AIF.CascadeBuild
