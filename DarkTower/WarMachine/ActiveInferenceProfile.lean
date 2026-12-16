import DarkTower.AIF.Construction

/-!
# The War Machine's three-layer active-inference profile

This module is a **War Machine application ruling**, not active inference per
se.  `DarkTower.AIF.SelectThenAct` says that processes can be nested to any
depth, and `DarkTower.AIF.Construction` says how a cascade generates the
policies of an enactment trial.  The War Machine chooses one concrete profile:

1. a task-selection trial selects a task;
2. for that task, a cascade-construction trial selects a fitted cascade;
3. for that cascade, an action-selection trial selects only policies generated
   by the selected cascade.

`ActiveInferenceProfile` instantiates the generic join twice.  Its
`actionEnacts` field prevents the third process from being an unrelated action
selector: the selected planning cascade determines its allowable policies.
`model` is therefore the exact three-layer process which a conforming War
Machine click must implement.

The small `LayerTrace` predicate makes the application ruling executable.  A
conforming trace passes, while a two-layer trace, a direct task-to-action
bypass, a swapped pair, and an unexplained fourth layer are rejected by
kernel evaluation.

## What is proved

* The profile has exactly the three named roles and exactly the two adjacent
  conditioning edges.
* Task selection cannot condition action selection directly.
* The constructed process is the generic `threeLayers` join used twice.
* Every action-selection trial in the profile enacts the cascade selected by
  its planning layer.
* The positive trace is conforming and the four structural falsifiers are not.

## Declared

* This does not claim that every active-inference system has three layers.
* Retrieval, fitting, stopping the cascade search, Agency dispatch and runtime
  record schemas are separate War Machine contracts.
* This does not yet give a record or rational checker for a whole three-layer
  run.  That is the remaining runtime-certificate boundary.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.WarMachine.PolicyPrecision

/-- The three control roles chosen for the War Machine.  This finite inventory
is an application decision, not a generic AIF definition. -/
inductive AIFLayer
  | taskSelection
  | cascadeConstruction
  | actionSelection
  deriving DecidableEq, Repr, Fintype

/-- The only direct conditioning edges in the concrete War Machine profile. -/
inductive AIFLayer.DirectlyConditions : AIFLayer → AIFLayer → Prop
  | taskToCascade : DirectlyConditions .taskSelection .cascadeConstruction
  | cascadeToAction : DirectlyConditions .cascadeConstruction .actionSelection

instance (a b : AIFLayer) : Decidable (AIFLayer.DirectlyConditions a b) := by
  cases a <;> cases b
  all_goals first
    | exact isTrue .taskToCascade
    | exact isTrue .cascadeToAction
    | exact isFalse (fun h => nomatch h)

/-- There is no conforming direct task-to-action edge: construction cannot be
bypassed and still count as this profile. -/
theorem AIFLayer.no_task_to_action :
    ¬ AIFLayer.DirectlyConditions .taskSelection .actionSelection := by
  intro h
  cases h

/-- Every role in the profile is one of the three named roles. -/
theorem AIFLayer.exact_inventory (l : AIFLayer) :
    l = .taskSelection ∨ l = .cascadeConstruction ∨ l = .actionSelection := by
  cases l <;> simp

/-- A rendered layer trace conforms only when it names the three roles once,
in the order in which the two `SelectThenAct` joins condition them. -/
def LayerTrace.Conforming (trace : List AIFLayer) : Prop :=
  trace = [.taskSelection, .cascadeConstruction, .actionSelection]

instance (trace : List AIFLayer) : Decidable (LayerTrace.Conforming trace) :=
  inferInstanceAs (Decidable (trace = [.taskSelection, .cascadeConstruction, .actionSelection]))

example : LayerTrace.Conforming
    [.taskSelection, .cascadeConstruction, .actionSelection] := by decide

/-- Falsifier: construction cannot be omitted. -/
example : ¬ LayerTrace.Conforming [.taskSelection, .actionSelection] := by decide

/-- Falsifier: a direct task-to-action path is not a substitute for the
planning layer. -/
example : ¬ LayerTrace.Conforming
    [.taskSelection, .actionSelection, .cascadeConstruction] := by decide

/-- Falsifier: planning and action selection cannot be exchanged. -/
example : ¬ LayerTrace.Conforming
    [.cascadeConstruction, .taskSelection, .actionSelection] := by decide

/-- Falsifier: an unexplained fourth control layer is outside this versioned
application profile. -/
example : ¬ LayerTrace.Conforming
    [.taskSelection, .cascadeConstruction, .actionSelection, .actionSelection] := by decide

/-- The concrete War Machine instantiation of generic hierarchical AIF.

`Task` is the action type of the top layer.  `Finset I` is the action type of
the planning layer: it selects a fitted cascade.  `Option I` is the action type
of the bottom layer: it selects one fitted square, or does nothing. -/
structure ActiveInferenceProfile
    (Task S₃ O₃ S₂ O₂ O₁ V I : Type*) (T₃ T₂ T₁ : ℕ)
    [Fintype Task] [DecidableEq Task]
    [Fintype S₃] [DecidableEq S₃] [Fintype O₃] [DecidableEq O₃]
    [Fintype S₂] [DecidableEq S₂] [Nonempty S₂]
    [Fintype O₂] [DecidableEq O₂] [Nonempty O₂]
    [Fintype O₁] [DecidableEq O₁]
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] where
  squares : I → DoubleSquare V
  situation : Task → Finset V
  taskCounts : Concentrations S₃ O₃ Task T₃
  taskBeta : PolicyTemperature
  taskLengthPositive : 0 < T₃
  planningCounts : Task → Concentrations S₂ O₂ (Finset I) T₂
  planningBeta : Task → PolicyTemperature
  planningLengthPositive : 0 < T₂
  actionTrial : Task → Finset I → Trial (Finset V) O₁ (Option I) T₁
  actionEnacts : ∀ task cascade,
    IsEnactmentOf squares (actionTrial task cascade) (situation task) cascade
  planningWitness : Task → Finset I → (ℕ → O₁) → O₂
  taskWitness : Task → (ℕ → O₂) → O₃

namespace ActiveInferenceProfile

variable {Task S₃ O₃ S₂ O₂ O₁ V I : Type*} {T₃ T₂ T₁ : ℕ}
  [Fintype Task] [DecidableEq Task]
  [Fintype S₃] [DecidableEq S₃] [Fintype O₃] [DecidableEq O₃]
  [Fintype S₂] [DecidableEq S₂] [Nonempty S₂]
  [Fintype O₂] [DecidableEq O₂] [Nonempty O₂]
  [Fintype O₁] [DecidableEq O₁]
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- For one selected task, the planning trial selects a cascade and sets up
the action trial which enacts that same cascade. -/
noncomputable def middle
    (p : ActiveInferenceProfile Task S₃ O₃ S₂ O₂ O₁ V I T₃ T₂ T₁)
    (task : Task) : SelectThenAct S₂ O₂ (Finset I) O₁ T₂ where
  outer := p.planningCounts task
  outerBeta := p.planningBeta task
  outer_pos := p.planningLengthPositive
  inner := fun cascade => (p.actionTrial task cascade).toProcess
  witness := p.planningWitness task

/-- The exact three-layer process: task selection outside, planning in the
middle, action selection inside. -/
noncomputable def model
    (p : ActiveInferenceProfile Task S₃ O₃ S₂ O₂ O₁ V I T₃ T₂ T₁) :
    SelectThenAct S₃ O₃ Task O₂ T₃ :=
  threeLayers p.taskCounts p.taskBeta p.taskLengthPositive p.middle p.taskWitness

/-- The outer action really selects the task which indexes the planning
process. -/
theorem model_inner
    (p : ActiveInferenceProfile Task S₃ O₃ S₂ O₂ O₁ V I T₃ T₂ T₁)
    (task : Task) :
    (p.model.inner task) = (p.middle task).toProcess := rfl

/-- The lower process is not an unrelated selector: for every task and
planning result, it enacts precisely the selected cascade. -/
theorem action_enacts_selected
    (p : ActiveInferenceProfile Task S₃ O₃ S₂ O₂ O₁ V I T₃ T₂ T₁)
    (task : Task) (cascade : Finset I) :
    IsEnactmentOf p.squares (p.actionTrial task cascade)
      (p.situation task) cascade :=
  p.actionEnacts task cascade

end ActiveInferenceProfile

end DarkTower.WarMachine
