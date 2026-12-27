import DarkTower.AIF.CascadeBuild

/-!
# Typed termination of cascade construction

Structure-learning sources motivate stopping when growth ends
(`futon2/holes/labs/wm-contract/refs/friston2023ssl.txt:99-101`), commitment
at an odds threshold
(`futon2/holes/labs/wm-contract/refs/friston2025reasoning.txt:600-606`), and a
prior bound on structure
(`futon2/holes/labs/wm-contract/refs/smith2020structure.txt:664-668`). Treating
exhaustion of that bound as an outcome distinct from hand-over is the War
Machine's design decision, not a claim made by those sources.

This module records that distinction without changing the existing build
model. In particular, its zero-weight theorem is a fact about the current
`buildHabit`: because that habit admits only `Allowable` policies, it cannot
produce a bound-reached outcome. A later evidence-licensed-hand-over packet
must give such sequences support.
-/

namespace DarkTower.AIF.CascadeBuild

variable {ι J : Type} [DecidableEq ι] [DecidableEq J]
variable {T : ℕ}

/-- A bounded build either hands over, or reaches its declared bound while
still building. -/
inductive BuildTermination
  | handed
  | boundReached
  deriving DecidableEq

/-- Classify a move sequence by whether it handed over before its bound. -/
def termination (π : Fin T → Move ι J) : BuildTermination :=
  if (stateOf π).phase = .building then .boundReached else .handed

theorem termination_handed_iff (π : Fin T → Move ι J) :
    termination π = .handed ↔ HandsOver π := by
  simp [termination, HandsOver]

theorem termination_boundReached_iff (π : Fin T → Move ι J) :
    termination π = .boundReached ↔ ¬ HandsOver π := by
  simp [termination, HandsOver]

/-- Reaching the bound and handing over are disjoint outcomes. -/
theorem boundReached_not_allowable {good : Finset ι → Finset J → Prop}
    {π : Fin T → Move ι J} (h : termination π = .boundReached) :
    ¬ Allowable good π := by
  exact fun ha => (termination_boundReached_iff π).mp h ha.1

/-- The retained result of a bounded construction run. -/
structure BuildResult (ι J : Type) [DecidableEq ι] [DecidableEq J] where
  finalState : Partial ι J
  bound : ℕ
  outcome : BuildTermination

/-- Retain the final partial cascade, declared bound, and typed outcome. -/
def resultOf (π : Fin T → Move ι J) : BuildResult ι J where
  finalState := stateOf π
  bound := T
  outcome := termination π

/-- At bound exhaustion the retained result is still in the building phase. -/
theorem resultOf_boundReached_phase {π : Fin T → Move ι J}
    (h : (resultOf π).outcome = .boundReached) :
    (resultOf π).finalState.phase = .building := by
  have hn := (termination_boundReached_iff π).mp h
  exact Decidable.not_not.mp hn

/-- At bound exhaustion all partial work is retained exactly as `built π`. -/
theorem resultOf_boundReached_built {π : Fin T → Move ι J}
    (_h : (resultOf π).outcome = .boundReached) :
    ((resultOf π).finalState.squares, (resultOf π).finalState.joinings) = built π := by
  rfl

/-- Fact about the current habit: a bound-reached sequence has zero weight.

The current build habit therefore cannot produce a bound-reached outcome.
A later evidence-licensed-hand-over packet must give such sequences support.
-/
theorem buildHabit_weight_of_boundReached (good : Finset ι → Finset J → Prop)
    (E₀ : Habit (Policy (Move ι J) T)) (π : Policy (Move ι J) T)
    (h : termination π = .boundReached) :
    (buildHabit good E₀).weight π = 0 := by
  simp [buildHabit, boundReached_not_allowable h]

/-- The empty move sequence is tidy and reaches its zero bound without
handing over. This is the simplest unconditional existence result: it needs
no finite supply of fresh squares or joinings. -/
theorem exists_tidy_boundReached_zero :
    ∃ π : Fin 0 → Move ι J,
      Tidy (List.ofFn π) start ∧ termination π = .boundReached := by
  let π : Fin 0 → Move ι J := Fin.elim0
  refine ⟨π, ?_, ?_⟩
  · simp [π, Tidy]
  · rw [termination_boundReached_iff]
    simp [HandsOver, stateOf, π, run, start]

end DarkTower.AIF.CascadeBuild
