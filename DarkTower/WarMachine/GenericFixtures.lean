import DarkTower.AIF.ReceivedTurn

/-! # Lean fixtures for the generic finite AIF engine

These are the two-state rational fixtures consumed by the Clojure generic
engine. They use the generic census definitions directly. In particular,
`ForwardModel.A s o` is `P(o|s)` and `ForwardModel.B u s s'` is
`P(s'|s,u)`.

The original single-step facts remain below. `Trial.beliefUnderReceived` and
`Trial.stepFreeEnergyReceived` now also state rows 3 and 4 over receipt streams.
Those trials have outcome type `Option Observation`; their likelihood assigns
probability zero to the explicit `none` (`couldNotSay`) outcome in every state.
Neither fixture receipt stream contains `couldNotSay`.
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

/-! ## Received-aware rows -/

/-- Lift a two-outcome model to the explicit optional outcome required by
`ReceivedTurn`; `none` has probability zero in every state. -/
def liftOptionModel (m : ForwardModel State Observation Action) :
    ForwardModel State (Option Observation) Action where
  A s o := match o with | some o => m.A s o | none => 0
  A_nonneg := by intro s o; cases o <;> simp [m.A_nonneg]
  A_colsum := by intro s; simp [m.A_colsum]
  B := m.B
  B_nonneg := m.B_nonneg
  B_rowsum := m.B_rowsum
  q₀ := m.q₀
  q₀_nonneg := m.q₀_nonneg
  q₀_sum := m.q₀_sum

def optionPreference : Preference (Option Observation) :=
  Preference.constant (fun _ => 1 / 3) (fun _ => by norm_num)

def optionTrial (m : ForwardModel State Observation Action) :
    Trial State (Option Observation) Action 2 where
  gen := ⟨liftOptionModel m, optionPreference, Habit.uniform _⟩
  betaPrior := ⟨1, one_pos⟩
  horizon_pos := by norm_num

def row3Policy : Policy Action 2 := ![0, 1]

def row3Receipts : ℕ → Received Observation
  | 0 => .said 1
  | _ => .nothing

/-- Row 3: the impossible first receipt destroys the belief immediately. -/
theorem row3_received_belief_zero :
    (optionTrial impossibleModel).beliefUnderReceived row3Receipts row3Policy 0 = none := by
  simp only [Trial.beliefUnderReceived, row3Receipts, Received.outcome]
  rw [bayesUpdate_eq_none_iff]
  norm_num [observationProbability, predictedState, row3Receipts, Received.outcome,
    optionTrial, liftOptionModel, impossibleModel, impossibleLikelihood, model,
    prior, initialBeliefAsBelief, initial, noTransition, Fin.sum_univ_two]

/-- Row 3: once absent, the belief stays absent at the following nothing step. -/
theorem row3_received_belief_one :
    (optionTrial impossibleModel).beliefUnderReceived row3Receipts row3Policy 1 = none := by
  exact (optionTrial impossibleModel).beliefUnderReceived_none_succ
    row3Receipts row3Policy 0 row3_received_belief_zero

/-- Row 3: a policy with no belief has infinite step free energy. -/
theorem row3_received_stepFreeEnergy_one :
    (optionTrial impossibleModel).stepFreeEnergyReceived row3Receipts row3Policy 1 = ⊤ := by
  exact (optionTrial impossibleModel).stepFreeEnergyReceived_of_none
    row3Receipts row3Policy 1 row3_received_belief_one

def pointBelief : Belief State where
  p := pointInitial
  nonneg := by intro s; fin_cases s <;> norm_num [pointInitial]
  sum_one := by norm_num [pointInitial, Fin.sum_univ_two]

def pointModel : ForwardModel State Observation Action where
  A := model.A
  A_nonneg := model.A_nonneg
  A_colsum := model.A_colsum
  B := model.B
  B_nonneg := model.B_nonneg
  B_rowsum := model.B_rowsum
  q₀ := pointInitial
  q₀_nonneg := pointBelief.nonneg
  q₀_sum := pointBelief.sum_one

def row4Policy : Policy Action 2 := ![0, 0]
def row4Receipts : ℕ → Received Observation := fun _ => .nothing

def row4PredictedBelief : Belief State where
  p s := if s = 0 then 4 / 5 else 1 / 5
  nonneg := by intro s; fin_cases s <;> norm_num
  sum_one := by norm_num [Fin.sum_univ_two]

private theorem belief_ext_p {a b : Belief State} (h : a.p = b.p) : a = b := by
  cases a with
  | mk ap an ass =>
    cases b with
    | mk bp bn bss =>
      dsimp at h
      cases h
      rfl

/-- Row 4: nothing at step zero preserves the point-mass initial belief. -/
theorem row4_received_belief_zero :
    (optionTrial pointModel).beliefUnderReceived row4Receipts row4Policy 0 =
      some pointBelief := by
  rw [(optionTrial pointModel).beliefUnderReceived_nothing_zero]
  · congr 1
  · rfl

/-- Row 4: the first action predicts `[4/5, 1/5]`; nothing then preserves it. -/
theorem row4_received_belief_one :
    (optionTrial pointModel).beliefUnderReceived row4Receipts row4Policy 1 =
      some row4PredictedBelief := by
  rw [(optionTrial pointModel).beliefUnderReceived_nothing_succ
    row4Receipts row4Policy 0 (by rfl) row4_received_belief_zero]
  congr 1
  apply belief_ext_p
  funext s
  fin_cases s <;>
    norm_num [predictedBelief, Trial.actionAt, policySeq, row4Policy, optionTrial,
      liftOptionModel, pointModel, model, transition, pointBelief, pointInitial,
      row4PredictedBelief, predictedState, Fin.sum_univ_two]

/-- Row 4: nothing received at step zero contributes zero free energy. -/
theorem row4_received_stepFreeEnergy_zero :
    (optionTrial pointModel).stepFreeEnergyReceived row4Receipts row4Policy 0 = 0 := by
  exact (optionTrial pointModel).stepFreeEnergyReceived_nothing_zero
    row4Receipts row4Policy rfl

/-- Row 4: nothing received at step one also contributes zero free energy. -/
theorem row4_received_stepFreeEnergy_one :
    (optionTrial pointModel).stepFreeEnergyReceived row4Receipts row4Policy 1 = 0 := by
  exact (optionTrial pointModel).stepFreeEnergyReceived_nothing_succ
    row4Receipts row4Policy 0 rfl row4_received_belief_zero

end

end DarkTower.WarMachine.GenericFixtures
