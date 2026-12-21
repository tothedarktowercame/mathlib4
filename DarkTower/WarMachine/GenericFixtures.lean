import DarkTower.AIF.Turn
import DarkTower.AIF.Received

/-! # Lean fixtures for the generic finite AIF engine

These are the two-state rational fixtures consumed by the Clojure generic
engine. They use the generic census definitions directly. In particular,
`ForwardModel.A s o` is `P(o|s)` and `ForwardModel.B u s s'` is
`P(s'|s,u)`.

`Trial.beliefUnder` cannot state the requested streams containing “nothing”:
its observation argument has type `ℕ → O`, not `ℕ → Received O`. `Received`
supplies single-step soft updates, but no Received-aware policy belief rollout.
Accordingly the final declarations below are explicitly single-step facts, not
claims about `beliefUnder`.
-/

namespace DarkTower.WarMachine.GenericFixtures

noncomputable section

open DarkTower.AIF
open DarkTower.AIF.Received
open PolicyRollout ExactBeliefTrajectory

abbrev State := Fin 2
abbrev Observation := Fin 2
abbrev Action := Fin 2

def likelihood (s o : Fin 2) : ℝ :=
  if s = 0 then (if o = 0 then 9 / 10 else 1 / 10)
  else (if o = 0 then 1 / 5 else 4 / 5)

def transition (u s s' : Fin 2) : ℝ :=
  if u = 0 then
    if s = 0 then (if s' = 0 then 4 / 5 else 1 / 5)
    else (if s' = 0 then 1 / 10 else 9 / 10)
  else
    if s = 0 then (if s' = 0 then 1 / 5 else 4 / 5)
    else (if s' = 0 then 9 / 10 else 1 / 10)

def initial (s : Fin 2) : ℝ := if s = 0 then 3 / 4 else 1 / 4

def model : ForwardModel State Observation Action where
  A := likelihood
  A_nonneg := by intro s o; fin_cases s <;> fin_cases o <;> norm_num [likelihood]
  A_colsum := by intro s; fin_cases s <;> norm_num [likelihood, Fin.sum_univ_two]
  B := transition
  B_nonneg := by
    intro u s s'; fin_cases u <;> fin_cases s <;> fin_cases s' <;> norm_num [transition]
  B_rowsum := by
    intro u s; fin_cases u <;> fin_cases s <;>
      norm_num [transition, Fin.sum_univ_two]
  q₀ := initial
  q₀_nonneg := by intro s; fin_cases s <;> norm_num [initial]
  q₀_sum := by norm_num [initial, Fin.sum_univ_two]

def prior : Belief State := initialBeliefAsBelief model

def predicted0 (s : State) : ℝ := if s = 0 then 5 / 8 else 3 / 8

/-- Row 1: generic state prediction uses `B u s s'`, with source state first. -/
theorem row1_predictedState :
    predictedState (model.B 0) prior.p = predicted0 := by
  funext s
  fin_cases s <;>
    norm_num [predictedState, model, transition, prior, initialBeliefAsBelief,
      initial, predicted0, Fin.sum_univ_two]

/-- Row 2 evidence: the predictive probability of outcome zero. -/
theorem row2_evidence :
    observationProbability model.A (model.B 0) 0 prior.p = 51 / 80 := by
  norm_num [observationProbability, predictedState, model, likelihood, transition,
    prior, initialBeliefAsBelief, initial, Fin.sum_univ_two]

def posterior0 : Belief State where
  p s := if s = 0 then 15 / 17 else 2 / 17
  nonneg := by intro s; fin_cases s <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

/-- Row 2: exact generic Bayes update after action zero and observation zero. -/
theorem row2_bayesUpdate :
    bayesUpdate model (model.B 0) (model.B_nonneg 0) 0 prior = some posterior0 := by
  have hexact : exactBeliefUpdate model.A (model.B 0) 0 prior.p =
      some posterior0.p := by
    norm_num [exactBeliefUpdate, ExactBeliefTrajectory.exactUpdate,
      observationProbability, predictedState, model, likelihood, transition,
      prior, initialBeliefAsBelief, initial, posterior0, Fin.sum_univ_two]
    funext s
    fin_cases s <;> norm_num [posterior0]
  have hm := bayesUpdate_p model (model.B 0) (model.B_nonneg 0) 0 prior
  rw [hexact] at hm
  cases hb : bayesUpdate model (model.B 0) (model.B_nonneg 0) 0 prior with
  | none => simp [hb] at hm
  | some q =>
      congr 1
      have hp : q.p = posterior0.p := by simpa [hb] using hm
      cases q with
      | mk p hn hs =>
          dsimp at hp ⊢
          cases hp
          rfl

def impossibleLikelihood (_s o : Fin 2) : ℝ := if o = 0 then 1 else 0

def impossibleModel : ForwardModel State Observation Action :=
  { model with
    A := impossibleLikelihood
    A_nonneg := by intro s o; fin_cases o <;> norm_num [impossibleLikelihood]
    A_colsum := by intro s; norm_num [impossibleLikelihood, Fin.sum_univ_two] }

/-- Row 3 evidence is zero for outcome one. -/
theorem row3_zero_evidence :
    observationProbability impossibleModel.A (impossibleModel.B 0) 1 prior.p = 0 := by
  norm_num [observationProbability, predictedState, impossibleModel,
    impossibleLikelihood, model, transition, prior, initialBeliefAsBelief,
    initial, Fin.sum_univ_two]

/-- Row 3 first part: exact Bayes refuses precisely the zero-evidence outcome. -/
theorem row3_bayesUpdate_none :
    bayesUpdate impossibleModel (impossibleModel.B 0)
      (impossibleModel.B_nonneg 0) 1 prior = none := by
  rw [bayesUpdate_eq_none_iff]
  exact row3_zero_evidence

def pointInitial (s : State) : ℝ := if s = 0 then 1 else 0

/-- Row 4's arithmetic premise, stated honestly as one transition step. -/
theorem row4_single_prediction :
    predictedState (model.B 0) pointInitial =
      fun s => if s = 0 then 4 / 5 else 1 / 5 := by
  funext s
  fin_cases s <;>
    norm_num [predictedState, model, transition, pointInitial, Fin.sum_univ_two]

def optionLikelihood (s : State) (o : Option Observation) : ℝ :=
  match o with | some o => model.A s o | none => 0

/-- A single “nothing received” soft update preserves a normalized predicted
belief. This is not a `Trial.beliefUnder` theorem. -/
theorem row4_single_nothing_update :
    softUpdate optionLikelihood (Received.nothing : Received Observation).vector
      (predictedState (model.B 0) pointInitial) =
      some (predictedState (model.B 0) pointInitial) := by
  apply softUpdate_nothing
  apply predictedState_sum
  · exact model.B_rowsum 0
  · norm_num [pointInitial, Fin.sum_univ_two]

end

end DarkTower.WarMachine.GenericFixtures
