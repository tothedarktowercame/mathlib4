import DarkTower.AIF.TrialLearning

/-!
# Select, then act: one trial nested inside each turn of another

`DarkTower.AIF.Turn` states a turn and `DarkTower.AIF.TrialLearning` a trial.
This module states two of them nested: an **outer** process whose action is
to select a task, and an **inner** process that works on the selected task.
The literature calls these the higher and the lower level of a deep temporal
model (Da Costa et al. 2020, appendix A.4, `refs/dacosta2020.txt:1285–1301`):

* "a state at the higher level corresponds to a trial of observation epochs
  at the lower level";
* "At the end of each trial at the lower level, the slower hand ticks once,
  which corresponds to a time-step at the higher level";
* "one computes free energy at the lower level by conditioning the
  probability distributions from Bayes rule by the variables from the higher
  levels. … Then, one computes the variational free energy at the higher
  levels by treating the lower levels as outcomes."

## What is stated

* **The nesting** (`SelectThenAct`): the outer counts and prior temperature;
  for each outer action `u` (a selected task) the inner trial it sets up
  (`inner u`); and `witness`, which reads the observations of one inner run
  as one outer observation.
  - *The selected task is data for the inner process*: the inner trial
    depends on the outer process only through the selected action. This is
    "conditioning … by the variables from the higher levels".
  - *The inner run is the outer process's observation*: this is "treating
    the lower levels as outcomes". The witness reads what the world showed
    the inner process, not the inner process's beliefs.
* **A nested run** (`NestedRun`): a run of the outer trial; for each outer
  turn, a run of the inner trial that turn's selected action sets up; and the
  join, that the outer observation at the next turn is the witness of that
  inner run.
* Both processes are the same `Trial`, with the same turn (`Trial.Yields`).
  Nothing in this module defines a second kind of turn.
* **Outer learning** (`NestedRun.learnOuter`): at the end of the outer trial
  the outer counts are updated by `Concentrations.learn`.

## What is proved

These hold by construction and are stated so that they can be cited:

* Two nested runs that select the same task at a turn set up the same inner
  trial there (`inner_eq_of_action_eq`).
* The outer observation at turn `t + 1` is determined by the selected task
  and the inner run's observations at turn `t` (`outer_obs_succ`).
* One outer turn holds one inner trial, so an outer trial of `T₂` turns
  holds `T₂ * T₁` inner turns (`innerTurns`).

## What this module does not claim

* Nothing here is about the War Machine's code or records.
* The census's `TwoLevelModel` indexes the lower model by the upper
  *outcome*. Here the inner trial is indexed by the outer *action*, the
  selected task. Both are "variables from the higher levels"; no theorem
  relates the two forms.
* What the selected task supplies to the inner trial (its starting state, its
  preferences, its available actions) is not broken down: `inner u` is a
  whole `Trial`.
* How what the inner process learns in one inner trial reaches a later inner
  trial (for the same task or another) is not stated. `inner` is fixed for
  the length of the outer trial.
* The outer observation at turn 0 is not explained by an inner run.
* How candidate policies are constructed at either level is not stated here.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyPrecision

/-- Two nested processes. The outer one selects (its action is a task); the
inner one acts on the selected task. Subscript 2 is the outer process and
subscript 1 the inner, as in the literature's higher and lower levels. -/
structure SelectThenAct (S₂ O₂ U₂ S₁ O₁ U₁ : Type*) (T₂ T₁ : ℕ)
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
    [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁] where
  /-- The outer process's learned counts. -/
  outer : Concentrations S₂ O₂ U₂ T₂
  /-- The outer process's prior policy temperature. -/
  outerBeta : PolicyTemperature
  outer_pos : 0 < T₂
  /-- The inner trial that the selected task sets up: the selected task is
  data for the inner process. -/
  inner : U₂ → Trial S₁ O₁ U₁ T₁
  /-- One inner run read as one outer observation. It reads the observations
  the world gave the inner process. -/
  witness : U₂ → (ℕ → O₁) → O₂

namespace SelectThenAct

variable {S₂ O₂ U₂ S₁ O₁ U₁ : Type*} {T₂ T₁ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁]
  [Nonempty S₂] [Nonempty O₂]

/-- The outer trial: the same `Trial` as any other. -/
noncomputable def outerTrial (N : SelectThenAct S₂ O₂ U₂ S₁ O₁ U₁ T₂ T₁) :
    Trial S₂ O₂ U₂ T₂ :=
  N.outer.trial N.outerBeta N.outer_pos

/-- The number of inner turns in one outer trial: one inner trial per outer
turn. -/
def innerTurns (_ : SelectThenAct S₂ O₂ U₂ S₁ O₁ U₁ T₂ T₁) : ℕ := T₂ * T₁

end SelectThenAct

/-- A run of two nested processes. -/
structure NestedRun {S₂ O₂ U₂ S₁ O₁ U₁ : Type*} {T₂ T₁ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
    [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁]
    [Nonempty S₂] [Nonempty O₂] [Fintype U₂] [DecidableEq U₂] [Fintype U₁] [DecidableEq U₁]
    (N : SelectThenAct S₂ O₂ U₂ S₁ O₁ U₁ T₂ T₁) where
  /-- The outer process's run: its observations and one result per turn. -/
  outerRun : TrialRun N.outerTrial
  /-- For each outer turn, a run of the inner trial that the selected task
  sets up. -/
  innerRun : ∀ t : Fin T₂, TrialRun (N.inner (outerRun.out t).action)
  /-- The join: the outer observation at the next turn is the witness of the
  inner run. -/
  joined : ∀ t : Fin T₂,
    outerRun.obs (t.val + 1) = N.witness (outerRun.out t).action (innerRun t).obs

namespace NestedRun

variable {S₂ O₂ U₂ S₁ O₁ U₁ : Type*} {T₂ T₁ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁]
  [Nonempty S₂] [Nonempty O₂] [Fintype U₂] [DecidableEq U₂] [Fintype U₁] [DecidableEq U₁]
  {N : SelectThenAct S₂ O₂ U₂ S₁ O₁ U₁ T₂ T₁}

/-- The task selected at outer turn `t`. -/
def selected (R : NestedRun N) (t : Fin T₂) : U₂ := (R.outerRun.out t).action

/-- The inner trial at outer turn `t` is the one the selected task sets up. -/
def innerTrial (R : NestedRun N) (t : Fin T₂) : Trial S₁ O₁ U₁ T₁ :=
  N.inner (R.selected t)

/-- The inner trial depends on the outer process only through the selected
task: two runs that select the same task at a turn set up the same inner
trial there. -/
theorem inner_eq_of_action_eq (R R' : NestedRun N) (t : Fin T₂)
    (h : R.selected t = R'.selected t) : R.innerTrial t = R'.innerTrial t := by
  unfold innerTrial
  rw [h]

/-- The outer observation at turn `t + 1` is the witness of the selected task
and the inner run at turn `t`. -/
theorem outer_obs_succ (R : NestedRun N) (t : Fin T₂) :
    R.outerRun.obs (t.val + 1) = N.witness (R.selected t) (R.innerRun t).obs :=
  R.joined t

/-- **Outer learning**: the outer counts after the outer trial, by the same
learning step as any trial. -/
noncomputable def learnOuter (R : NestedRun N) : Concentrations S₂ O₂ U₂ T₂ :=
  N.outer.learn N.outerBeta N.outer_pos R.outerRun

/-- The nesting for the next outer trial: the outer counts are the learned
ones; the rest is carried over. -/
noncomputable def next (R : NestedRun N) : SelectThenAct S₂ O₂ U₂ S₁ O₁ U₁ T₂ T₁ :=
  { N with outer := R.learnOuter }

theorem next_inner (R : NestedRun N) : R.next.inner = N.inner := rfl

theorem next_witness (R : NestedRun N) : R.next.witness = N.witness := rfl

end NestedRun

end DarkTower.AIF
