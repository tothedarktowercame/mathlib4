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

* **A process** (`Process`): something that can be run and shows
  observations. A trial is a process (`Trial.toProcess`).
* **The nesting** (`SelectThenAct`): the outer counts and prior temperature;
  for each outer action `u` (a selected task) the inner process it sets up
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
* The outer process is a `Trial`, with the same turn (`Trial.Yields`) as any
  other. Nothing in this module defines a second kind of turn.
* **A select-then-act is itself a process** (`SelectThenAct.toProcess`), so it
  can be the inner part of another: "there is no limit to the number of
  layers one can stack" (`refs/dacosta2020.txt:1297`). `threeLayers` is the
  join used twice: select a task; build a pattern language for it; select
  actions from that language.
* **Outer learning** (`NestedRun.learnOuter`): at the end of the outer trial
  the outer counts are updated by `Concentrations.learn`.

## What is proved

These hold by construction and are stated so that they can be cited:

* Two nested runs that select the same task at a turn set up the same inner
  trial there (`inner_eq_of_action_eq`).
* The outer observation at turn `t + 1` is determined by the selected task
  and the inner run's observations at turn `t` (`outer_obs_succ`).
* One outer turn holds one inner run (by the type of `NestedRun.innerRun`).

## What this module does not claim

* Nothing here is about the War Machine's code or records.
* The census's `TwoLevelModel` indexes the lower model by the upper
  *outcome*. Here the inner trial is indexed by the outer *action*, the
  selected task. Both are "variables from the higher levels"; no theorem
  relates the two forms.
* What the selected task supplies to the inner process (its starting state,
  its preferences, its available actions) is not broken down: `inner u` is a
  whole process.
* How what the inner process learns in one inner run reaches a later inner
  run (for the same task or another) is not stated. `inner` is fixed for the
  length of the outer trial.
* What each of the three layers is in the War Machine's terms, and the
  correspondence with the phases of a mission (Joe, 2026-12-13: IDENTIFY as
  task selection, MAP as gathering the particulars, ARGUE as building the
  cascade, VERIFY as selecting actions), are not stated in Lean.
* The outer observation at turn 0 is not explained by an inner run.
* How candidate policies are constructed at either level is not stated here.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyPrecision

universe w

/-! ## A process: something that can be run and shows observations -/

/-- A process whose runs show observations of type `O`. A trial is one; so is
a select-then-act. This is what lets the nesting go to any depth: the inner
part of a select-then-act is a process, and a select-then-act is a process. -/
structure Process.{u, r} (O : Type u) : Type (max u (r + 1)) where
  /-- The runs of the process. -/
  Run : Type r
  /-- What the world showed during a run. -/
  obs : Run → ℕ → O

/-- A trial as a process: its runs are `TrialRun`s. -/
def Trial.toProcess {S O U : Type*} {T : ℕ} [Fintype S] [DecidableEq S] [Fintype O]
    [DecidableEq O] [Fintype U] [DecidableEq U] (x : Trial S O U T) : Process O where
  Run := TrialRun x
  obs := fun r => r.obs

/-- Two nested processes. The outer one selects (its action is a task, or
whatever is selected); the inner one acts on what was selected. Subscript 2
is the outer process and subscript 1 the inner, as in the literature's higher
and lower levels. The inner one is any process, so it may itself be a
select-then-act. -/
structure SelectThenAct (S₂ O₂ U₂ O₁ : Type*) (T₂ : ℕ)
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] where
  /-- The outer process's learned counts. -/
  outer : Concentrations S₂ O₂ U₂ T₂
  /-- The outer process's prior policy temperature. -/
  outerBeta : PolicyTemperature
  outer_pos : 0 < T₂
  /-- The inner process that the selected action sets up: what was selected is
  data for the inner process. -/
  inner : U₂ → Process.{_, w} O₁
  /-- One inner run read as one outer observation. It reads the observations
  the world gave the inner process. -/
  witness : U₂ → (ℕ → O₁) → O₂

namespace SelectThenAct

variable {S₂ O₂ U₂ O₁ : Type*} {T₂ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  [Nonempty S₂] [Nonempty O₂]

/-- The outer trial: the same `Trial` as any other. -/
noncomputable def outerTrial (N : SelectThenAct S₂ O₂ U₂ O₁ T₂) : Trial S₂ O₂ U₂ T₂ :=
  N.outer.trial N.outerBeta N.outer_pos

end SelectThenAct

/-- A run of two nested processes. -/
structure NestedRun {S₂ O₂ U₂ O₁ : Type*} {T₂ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
    [Nonempty S₂] [Nonempty O₂] [Fintype U₂] [DecidableEq U₂]
    (N : SelectThenAct S₂ O₂ U₂ O₁ T₂) where
  /-- The outer process's run: its observations and one result per turn. -/
  outerRun : TrialRun N.outerTrial
  /-- For each outer turn, a run of the inner process that the selected action
  sets up. -/
  innerRun : ∀ t : Fin T₂, (N.inner (outerRun.out t).action).Run
  /-- The join: the outer observation at the next step is the witness of the
  inner run. -/
  joined : ∀ t : Fin T₂,
    outerRun.obs (t.val + 1) =
      N.witness (outerRun.out t).action
        ((N.inner (outerRun.out t).action).obs (innerRun t))

/-- **A select-then-act is a process**, so it can be the inner part of
another: its runs are nested runs, and what it shows is what its outer
process observed. -/
def SelectThenAct.toProcess {S₂ O₂ U₂ O₁ : Type*} {T₂ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
    [Nonempty S₂] [Nonempty O₂] [Fintype U₂] [DecidableEq U₂]
    (N : SelectThenAct S₂ O₂ U₂ O₁ T₂) : Process O₂ where
  Run := NestedRun N
  obs := fun R => R.outerRun.obs

namespace NestedRun

variable {S₂ O₂ U₂ O₁ : Type*} {T₂ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  [Nonempty S₂] [Nonempty O₂] [Fintype U₂] [DecidableEq U₂]
  {N : SelectThenAct S₂ O₂ U₂ O₁ T₂}

/-- What was selected at outer turn `t`. -/
def selected (R : NestedRun N) (t : Fin T₂) : U₂ := (R.outerRun.out t).action

/-- The inner process at outer turn `t` is the one the selected action sets up. -/
def innerProcess (R : NestedRun N) (t : Fin T₂) : Process O₁ :=
  N.inner (R.selected t)

/-- The inner process depends on the outer one only through what was
selected: two runs that select the same thing at a turn set up the same inner
process there. -/
theorem inner_eq_of_action_eq (R R' : NestedRun N) (t : Fin T₂)
    (h : R.selected t = R'.selected t) : R.innerProcess t = R'.innerProcess t := by
  unfold innerProcess
  rw [h]

/-- The outer observation at step `t + 1` is the witness of what was selected
and the inner run at turn `t`. -/
theorem outer_obs_succ (R : NestedRun N) (t : Fin T₂) :
    R.outerRun.obs (t.val + 1) =
      N.witness (R.selected t) ((N.inner (R.selected t)).obs (R.innerRun t)) :=
  R.joined t

/-- **Outer learning**: the outer counts after the outer trial, by the same
learning step as any trial. -/
noncomputable def learnOuter (R : NestedRun N) (η : ℝ) (hη : 0 ≤ η) :
    Concentrations S₂ O₂ U₂ T₂ :=
  N.outer.learn N.outerBeta N.outer_pos η hη R.outerRun

/-- The nesting for the next outer trial: the outer counts are the learned
ones; the rest is carried over. -/
noncomputable def next (R : NestedRun N) (η : ℝ) (hη : 0 ≤ η) :
    SelectThenAct S₂ O₂ U₂ O₁ T₂ :=
  { N with outer := R.learnOuter η hη }

theorem next_inner (R : NestedRun N) (η : ℝ) (hη : 0 ≤ η) :
    (R.next η hη).inner = N.inner := rfl

theorem next_witness (R : NestedRun N) (η : ℝ) (hη : 0 ≤ η) :
    (R.next η hη).witness = N.witness := rfl

end NestedRun

/-! ## Three layers: the same join used twice

Select a task; build a pattern language for it; select actions from that
language. Each layer is a `Trial`. The join between the first and the second
and the join between the second and the third are the same `SelectThenAct`. -/

/-- Three nested processes, built from the one join: the middle and innermost
layers form a select-then-act, which is the inner process of the outermost. -/
def threeLayers {S₃ O₃ U₃ S₂ O₂ U₂ O₁ : Type*} {T₃ T₂ : ℕ}
    [Fintype S₃] [DecidableEq S₃] [Fintype O₃] [DecidableEq O₃]
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
    [Nonempty S₂] [Nonempty O₂] [Fintype U₂] [DecidableEq U₂]
    (top : Concentrations S₃ O₃ U₃ T₃) (topBeta : PolicyTemperature) (top_pos : 0 < T₃)
    (middle : U₃ → SelectThenAct S₂ O₂ U₂ O₁ T₂)
    (witness : U₃ → (ℕ → O₂) → O₃) : SelectThenAct S₃ O₃ U₃ O₂ T₃ where
  outer := top
  outerBeta := topBeta
  outer_pos := top_pos
  inner := fun u => (middle u).toProcess
  witness := witness

end DarkTower.AIF
