import DarkTower.AIF.TrialLearning

/-!
# What a level receives from below at a step

Diagram queue DQ5 (`futon2 wm-defproject.clj`); pattern
`futon3 library/aif/what-a-finished-run-sends-back.flexiarg`, accepted by Joe
2026-12-13. A finished run sends back one observation in the kinds the choice
predicted over. Two things have to be kept apart:

* **the run could not say** which outcome occurred. That is an outcome: the
  likelihood has a row for it, the preference has a mass for it, and the
  choice can learn that an option tends not to report;
* **nothing was received** for the step. That is not an outcome: the belief
  stays at what was predicted, and no count is added.

`Received O` names the three cases. The outcome type the model is over is
`Option O`, with `none` for "could not say"; `Received.vector` is what the
level reads, in the soft form of `SoftPerception`: a point mass for an
outcome and for "could not say", and the zero vector for nothing received.

* `softLikelihood_said`, `softLikelihood_couldNotSay`: an outcome, and "could
  not say", are read through their own rows of the likelihood.
* `softLikelihood_nothing`: with nothing received the likelihood is 1 in
  every state; `softUpdate_nothing`: the belief is the predicted one.
* `step_nothing`: nothing received adds no likelihood count;
  `step_couldNotSay`: "could not say" adds its count to its own row and to no
  other.
* `Received.stream_said`: a run in which every step said an outcome is the
  stream of point masses of `TrialLearning`.

## Declared

* `Received` is for one kind of outcome. With several kinds (`Modalities`)
  each kind has its own `Received`; that is not assembled here.
* The term of `F` for a step with nothing received is not stated; with
  likelihood 1 the evidence of the step is 1.
* What the War Machine's code does at present is in futon2
  `holes/labs/wm-contract/dq5-trace-previous-run-outcome.md`: it has a
  preference mass for "not yet evaluated" before a run ends, and treats a
  finished run whose ending cannot be read as nothing received.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine

set_option linter.unusedSectionVars false

/-- **What a level receives from below at a step.** -/
inductive Received (O : Type*) where
  /-- The run reported outcome `o`. -/
  | said (o : O)
  /-- The run finished and could not say which outcome occurred. -/
  | couldNotSay
  /-- Nothing was received for this step. -/
  | nothing

namespace Received

variable {O : Type*} [DecidableEq O]

/-- What is read, as a weighting over the model's outcomes `Option O`
(`none` is "could not say"). -/
def vector : Received O → Option O → ℝ
  | said o => fun o' => if o' = some o then 1 else 0
  | couldNotSay => fun o' => if o' = none then 1 else 0
  | nothing => fun _ => 0

theorem vector_nonneg (r : Received O) (o : Option O) : 0 ≤ r.vector o := by
  cases r <;> simp only [vector] <;> first | split_ifs <;> norm_num | exact le_rfl

/-- The total weight read: 1 for an outcome or "could not say", 0 for
nothing. -/
theorem vector_sum [Fintype O] (r : Received O) :
    ∑ o, r.vector o = match r with | nothing => 0 | _ => 1 := by
  cases r <;> simp [vector]

/-- What a run reads over its steps. -/
def stream (r : ℕ → Received O) : ℕ → Option O → ℝ := fun t => (r t).vector

/-- A run in which every step said an outcome reads the point masses. -/
theorem stream_said (o : ℕ → O) :
    stream (fun t => said (o t)) = pointStream fun t => some (o t) := rfl

end Received

section Reading

variable {S O : Type*} [Fintype S] [Fintype O] [DecidableEq O]

/-- An outcome is read through its row of the likelihood. -/
theorem softLikelihood_said (A : S → Option O → ℝ) (o : O) (s : S) :
    softLikelihood A (Received.said o).vector s = A s (some o) :=
  softLikelihood_point A (some o) s

/-- **"Could not say" is read through its own row of the likelihood**, so it
can move the belief like any other outcome. -/
theorem softLikelihood_couldNotSay (A : S → Option O → ℝ) (s : S) :
    softLikelihood A (Received.couldNotSay : Received O).vector s = A s none :=
  softLikelihood_point A none s

/-- **With nothing received the likelihood is 1 in every state.** -/
theorem softLikelihood_nothing (A : S → Option O → ℝ) (s : S) :
    softLikelihood A (Received.nothing : Received O).vector s = 1 := by
  simp [softLikelihood, Received.vector]

/-- **With nothing received the belief is the predicted one.** -/
theorem softUpdate_nothing (A : S → Option O → ℝ) (prior : S → ℝ) (hsum : ∑ s, prior s = 1) :
    softUpdate A (Received.nothing : Received O).vector prior = some prior := by
  have hE : softEvidence A (Received.nothing : Received O).vector prior = 1 := by
    simp [softEvidence, softLikelihood_nothing, hsum]
  unfold softUpdate
  rw [hE]
  simp [softLikelihood_nothing]

/-- **Nothing received adds no likelihood count**, at any learning rate. -/
theorem step_nothing (a : DirichletLearning.DirichletParams (Option O) S) (η : ℝ) (x : S → ℝ)
    (h1 : ∀ o, 0 ≤ η * (Received.nothing : Received O).vector o) (h2 : ∀ s, 0 ≤ x s) :
    DirichletLearning.step a
      ((fun o => η * (Received.nothing : Received O).vector o), x) h1 h2 = a :=
  DirichletLearning.ext fun o s => by simp [DirichletLearning.step, Received.vector]

/-- **"Could not say" adds its count to its own row**, weighted by the state
estimate, and to no other row. -/
theorem step_couldNotSay (a : DirichletLearning.DirichletParams (Option O) S) (η : ℝ)
    (x : S → ℝ) (h1 : ∀ o, 0 ≤ η * (Received.couldNotSay : Received O).vector o)
    (h2 : ∀ s, 0 ≤ x s) (o : Option O) (s : S) :
    (DirichletLearning.step a
      ((fun o => η * (Received.couldNotSay : Received O).vector o), x) h1 h2).conc o s =
      a.conc o s + if o = none then η * x s else 0 := by
  simp only [DirichletLearning.step, Received.vector]
  split_ifs <;> simp

end Reading

end DarkTower.AIF
