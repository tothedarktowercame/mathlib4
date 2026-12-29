import DarkTower.WarMachine.LifecycleJointFixture

/-! # Task turn readouts

The task trial reads the lower estimates through the join. The same kernel
and stream feed perception, policy weighting and the recorded turn.
-/

namespace DarkTower.WarMachine.TaskTurnReadouts

open DarkTower.AIF DarkTower.AIF.PolicyPrecision

set_option autoImplicit false
noncomputable section

section Task

variable {S O M D W : Type} {T : ℕ} [Fintype S] [DecidableEq S]
  [Fintype O] [DecidableEq O] [Fintype M] [DecidableEq M] [Fintype D] [Fintype W]
  (x : Trial S O M T) (j : Join O D S W) (passed : ℕ → D → ℝ)

/-- The task belief under each policy after reading the estimates through step t. -/
def taskBelief : Policy M T → ℕ → Option (Belief S) :=
  x.softBeliefUnder (j.kernel x.gen.model.A)
    (j.kernel_nonneg _ x.gen.model.A_nonneg) (fun t => j.up (passed t))

/-- Cumulative variational free energy on the same evidence stream. -/
def taskF : Policy M T → ℕ → EReal :=
  x.softFreeEnergy (j.kernel x.gen.model.A)
    (j.kernel_nonneg _ x.gen.model.A_nonneg) (fun t => j.up (passed t))

def taskPosterior (β : PolicyTemperature) (t : ℕ) : Policy M T → ENNReal :=
  x.posteriorFrom (taskBelief x j passed) (taskF x j passed) β t

def taskSettled (β : PolicyTemperature) (t : ℕ) : Prop :=
  x.SettledFrom (taskBelief x j passed) (taskF x j passed) β t

theorem taskTurn (t : ℕ) (ht : t < T) (r : TurnOutput M) :
    x.SoftYields (j.kernel x.gen.model.A) (j.kernel_nonneg _ x.gen.model.A_nonneg)
      (fun k => j.up (passed k)) t ht r ↔
    taskSettled x j passed r.temperature t ∧
      x.SelectsFrom (taskBelief x j passed) (taskF x j passed) r.temperature t ht r.action :=
  Iff.rfl

end Task

namespace Singleton

open LifecycleJointFixture

/-- The upper run underlying `concrete`, with no outside reply. -/
abbrev upper := stock (fun _ => none)
def turn : TurnOutput (Fin A) := upper.halt.turn 0 Nat.one_pos

def belief : Policy (Fin A) 1 → ℕ → Option (Belief (Fin S)) :=
  taskBelief X J upper.passedState

def freeEnergy : Policy (Fin A) 1 → ℕ → EReal :=
  taskF X J upper.passedState

def posterior : Policy (Fin A) 1 → ENNReal :=
  taskPosterior X J upper.passedState turn.temperature 0

def settled : Prop := taskSettled X J upper.passedState turn.temperature 0

theorem recordedTurn :
    settled ∧ X.SelectsFrom belief freeEnergy turn.temperature 0 Nat.one_pos turn.action :=
  (taskTurn X J upper.passedState 0 Nat.one_pos turn).mp (upper.halt.yields 0 Nat.one_pos)

/-- Step zero is the action turn. The stop at step one has its own temperature. -/
theorem recordedReadouts :
    ∃ step, concrete.core.step 0 = some step ∧
      step.beta = turn.temperature.beta ∧ step.action = some turn.action ∧
      (∀ i, step.belief i = (belief (step.policy i) 0).map (·.p)) ∧
      (∀ i, (step.F i).value = (belief (step.policy i) 0).map
        (fun _ => (freeEnergy (step.policy i) 0).toReal)) ∧
      (∀ i, step.posterior i = (posterior (step.policy i)).toReal) ∧ settled := by
  let e := OutsideKindRecordOfRun.tags L E
  let k := J.kernel X.gen.model.A
  let hk := J.kernel_nonneg _ X.gen.model.A_nonneg
  let v := fun t => J.up (upper.passedState t)
  let y := X.reindexObs (LifecycleUpperOutside.whole I)
  let b := y.softBeliefUnder (fun s i => k s (e i)) (fun s i => hk s (e i))
    (fun t i => v t (e i))
  let f := y.softFreeEnergy (fun s i => k s (e i)) (fun s i => hk s (e i))
    (fun t i => v t (e i))
  have hb : b = belief := by
    funext p t
    unfold b y
    rw [Trial.reindexObs_softBeliefUnder]
    exact X.softBeliefUnder_input_eq k hk v _ _ _ (softLikelihood_stream_equiv e k v) p t
  have hf : f = freeEnergy := by
    funext p t
    unfold f y
    rw [Trial.reindexObs_softFreeEnergy]
    exact X.softFreeEnergy_input_eq k hk v _ _ _ (softLikelihood_stream_equiv e k v) p t
  refine ⟨_, rfl, rfl, rfl, ?_, ?_, ?_, recordedTurn.1⟩
  · intro i
    change (b _ 0).map (·.p) = (belief _ 0).map (·.p)
    rw [hb]
    rfl
  · intro i
    change (b _ 0).map (fun _ => (f _ 0).toReal) =
      (belief _ 0).map (fun _ => (freeEnergy _ 0).toReal)
    rw [hb, hf]
    rfl
  · intro i
    change (y.posteriorFrom b f turn.temperature 0 _).toReal = (posterior _).toReal
    unfold y
    rw [hb, hf, Trial.reindexObs_posteriorFrom]
    rfl

end Singleton
end

end DarkTower.WarMachine.TaskTurnReadouts
