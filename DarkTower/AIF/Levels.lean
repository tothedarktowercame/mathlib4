import DarkTower.AIF.DeepTrial

/-!
# More than two levels: every level is a run to the level above

Diagram queue DQ3 (`futon2 wm-defproject.clj`); design agreed with claude-11
(whistle r20, 2026-12-13). `DeepTrial.DeepRun` is two levels, with a trial
below. The literature allows any number ("there is no limit to the number of
layers one can stack", `refs/dacosta2020.txt:1297`). This module states what
a level must offer the level above it, and shows that two levels joined
offer the same, so that levels stack to any depth.

* `HandedDown`: what a level receives from above. It holds the belief about
  the level's first state, and nothing else.
* `Level`: **a level seen from above.** It carries a state between its runs
  (`State`), from which it has its own belief about its first state
  (`prior`); from a carried state and what is handed down it has runs
  (`Run`); a run passes up its estimate of its first state (`estimate`),
  reports how many steps it took (`steps`) and how many steps were taken at
  the bottom (`totalSteps`), and leaves the state to carry (`next`).
* `Level.ofTrial`: a trial read from counts is a level.
* `Join`: **the join between two levels**: a descent from the upper level's
  predicted outcome to the lower level's first-state belief, and a reading of
  the lower estimate as the upper level's soft input, with the kernel it is
  read through. What the upper counts learn from is the upper level's own
  business (`Upper.learn`). `Link.join`: the one-kind link of `DeepLink` is a
  join; the per-factor link with the per-kind reading is in `LevelsKinds`.
* `DeepRunOver`: a run of an upper trial over any lower level, through any
  join. `DeepRun.toOver`, `DeepRunOver.toDeepRun`: with a trial below and the
  one-kind link it is `DeepRun`, field for field.
* `Upper`: what the upper level of a pair supplies: its carried state, the
  trial that state gives, the join, and its learning.
  `Upper.ofCounts`: counts with the one-kind link.
* `Trial.predictedStateAt_congr_before`, `DeepRunOver.predicted_congr_before`:
  **what is predicted for a step, and so handed down, does not depend on
  what is passed up at that step or later.** The belief that descends is the
  upper level's prior for the step, not its posterior after it.
* `Level.stack`: **two levels joined are a level.** What it passes up is the
  upper trial's estimate of its own first state, smoothed and averaged over
  policies, read from the same soft inputs as its turns.
* `Level.tower`, `Level.tower_totalSteps`: a tower with the same types at
  every level, and the number of bottom-level steps in a run of `n + 1`
  levels of length `T`: `(T + 1)^(n + 1)`. A tower with different types at
  each level is built by applying `stack` by hand; `stack` is the induction
  step in either case.

## Declared

* **Only the first-state belief is handed down.** The reference also hands
  down preferences and habit (`spm_MDP_VB_X.m:620–638`); the papers read
  state only the first-state belief (`DeepLink` has the two other links on
  their own). `HandedDown` is a structure so that they can be added without
  changing `Level`.
* **Only the estimate of the first state is passed up** (`:655`). The lower
  run's free energy, evidence and actions are not part of the interface;
  they belong to the record of a run.
* **What is carried between runs is the level's `State`**: counts, and the
  states of the levels below. The reference's update between lower trials
  (`spm_MDP_update`, `:563–568`) was not in the copy read, and may carry
  more.
* **A level whose first-state belief is handed down by the one-kind link
  still learns its own first-state counts and never reads them**
  (`Link.carry_d`). With `FactorLink.join` the factors that are not linked do
  read them: they start from the level's own `prior`, as in the reference
  (`spm_MDP_VB_X.m:579–590` overwrites only the linked factors).
* The state type of a level is general. Several state factors and several
  kinds of outcome enter through the join (`FactorLink`), not through
  `Level`.
* All types here are in one universe.
* Lengths are fixed here: `steps` is `T + 1` for a trial, and
  `tower_totalSteps` is an exact count. A run that ends on a condition is in
  `Stopping`, where the planned lengths give an upper bound
  (`Level.towerStopping_totalSteps_le`) and this module's levels are the case
  of a test that never holds.
* Existence of a run is not proved, as for `DeepRun`.
-/

namespace DarkTower.AIF

open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

universe u

/-- **What a level receives from above**: the belief about its first state. -/
structure HandedDown (S₁ : Type u) [Fintype S₁] where
  first : Belief S₁

/-- **A level seen from above**, over the type `S₁` of its states. -/
structure Level (S₁ : Type u) [Fintype S₁] where
  /-- What the level carries between its runs. -/
  State : Type u
  /-- The level's own belief about its first state, from what it carries. A
  join may read it for the part of the state the level above does not set. -/
  prior : State → Belief S₁
  /-- The runs from a carried state and what is handed down. -/
  Run : State → HandedDown S₁ → Type u
  /-- What a run passes up: its estimate of its first state. -/
  estimate : ∀ {c h}, Run c h → S₁ → ℝ
  estimate_nonneg : ∀ {c h} (r : Run c h) (s : S₁), 0 ≤ estimate r s
  /-- The steps the level itself took. -/
  steps : ∀ {c h}, Run c h → ℕ
  /-- The steps taken at the bottom level during the run. -/
  totalSteps : ∀ {c h}, Run c h → ℕ
  /-- What the level carries to its next run. -/
  next : ∀ {c h}, Run c h → State

/-- **A trial read from counts is a level.** A run is a run of the trial the
counts give, started from the belief handed down; it passes up its smoothed
estimate of its first state, and carries the counts after learning. -/
noncomputable def Level.ofTrial {S₁ O₁ U₁ : Type u} [Fintype S₁] [DecidableEq S₁]
    [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁] [Nonempty S₁] [Nonempty O₁]
    {T₁ : ℕ} (β : PolicyTemperature) (hT : 0 < T₁) (η : ℝ) (hη : 0 ≤ η) : Level S₁ where
  State := Concentrations S₁ O₁ U₁ T₁
  prior := fun c => initialBeliefAsBelief (c.trial β hT).gen.model
  Run := fun c h =>
    TrialRun ((c.trial β hT).withInitial h.first.p h.first.nonneg h.first.sum_one)
  estimate := fun r => r.stateEstimate 0
  estimate_nonneg := fun r s => r.stateEstimate_nonneg 0 s
  steps := fun _ => T₁ + 1
  totalSteps := fun _ => T₁ + 1
  next := fun {c} {_} r => c.learnFrom η hη r

/-- **The join between two levels.** `O₂` is the upper level's outcome type,
`S₁` the lower level's state type, `S₂` the upper level's state type, and `Ω`
the type of what the upper level reads from below. -/
structure Join (O₂ S₁ S₂ Ω : Type u) [Fintype O₂] [Fintype S₁] where
  /-- From the upper level's predicted outcome, and the lower level's own
  belief about its first state, to the belief the lower level starts from. -/
  descend : (O₂ → ℝ) → (S₁ → ℝ) → S₁ → ℝ
  descend_nonneg : ∀ P q, (∀ o, 0 ≤ P o) → (∀ s, 0 ≤ q s) → ∀ s, 0 ≤ descend P q s
  descend_sum : ∀ P q, ∑ o, P o = 1 → ∑ s, q s = 1 → ∑ s, descend P q s = 1
  /-- The lower level's estimate as the upper level's soft input. -/
  up : (S₁ → ℝ) → Ω → ℝ
  /-- The kernel the soft input is read through, from the upper likelihood. -/
  kernel : (S₂ → O₂ → ℝ) → S₂ → Ω → ℝ
  kernel_nonneg : ∀ A, (∀ s o, 0 ≤ A s o) → ∀ s ω, 0 ≤ kernel A s ω

/-- What a join hands down from a predicted upper outcome. -/
def Join.hand {O₂ S₁ S₂ Ω : Type u} [Fintype O₂] [Fintype S₁] (J : Join O₂ S₁ S₂ Ω)
    (P : O₂ → ℝ) (hP : ∀ o, 0 ≤ P o) (hsum : ∑ o, P o = 1) (q : Belief S₁) : HandedDown S₁ :=
  ⟨⟨J.descend P q.p, J.descend_nonneg P q.p hP q.nonneg, J.descend_sum P q.p hsum q.sum_one⟩⟩

/-- **The one-kind link is a join**: `D = link·O` down, whatever the lower
level's own first-state belief; the lower estimate read as it is through the
paper's `D` (`Link.kernel`). -/
def Link.join {O₂ S₁ S₂ : Type u} [Fintype O₂] [Fintype S₁] (L : Link O₂ S₁) :
    Join O₂ S₁ S₂ S₁ where
  descend := fun P _ => L.descend P
  descend_nonneg := fun P _ hP _ s => L.descend_nonneg P hP s
  descend_sum := fun P _ h _ => (L.descend_sum P).trans h
  up := fun X => X
  kernel := fun A => L.kernel A
  kernel_nonneg := fun A hA => L.kernel_nonneg A hA

/-! ## A run of an upper trial over any lower level -/

/-- **A run of an upper trial over a lower level, through a join.** As
`DeepRun`, with the lower trial replaced by any level and the link by any
join. At every upper step, the first included, the upper level predicts its
outcome, the join hands that down, the lower level runs from the state it
carries, what it passes up is read by the upper level, which takes its turn,
and the lower level's state is carried to the next upper step. -/
structure DeepRunOver {S₂ O₂ U₂ S₁ Ω : Type u} {T₂ : ℕ}
    [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
    [Fintype S₁] [Fintype Ω]
    (lower : Level S₁) (J : Join O₂ S₁ S₂ Ω) (x₂ : Trial S₂ O₂ U₂ T₂) (c₁ : lower.State) where
  /-- What the lower level passed up at each upper step. -/
  passedState : ℕ → S₁ → ℝ
  /-- The upper level's result at each of its turns. -/
  out : Fin T₂ → TurnOutput U₂
  /-- Each upper turn is a turn on what has been passed up so far. -/
  yields : ∀ t : Fin T₂,
    x₂.SoftYields (J.kernel x₂.gen.model.A) (J.kernel_nonneg _ x₂.gen.model.A_nonneg)
      (fun τ => J.up (passedState τ)) t.val t.isLt (out t)
  /-- The upper level's predicted outcome at each step. -/
  predicted : ℕ → O₂ → ℝ
  predicted_nonneg : ∀ t o, 0 ≤ predicted t o
  predicted_sum : ∀ t, ∑ o, predicted t o = 1
  predicted_eq : ∀ t, t ≤ T₂ → ∀ o,
    predicted t o = x₂.predictedOutcomeAt (J.kernel x₂.gen.model.A)
      (J.kernel_nonneg _ x₂.gen.model.A_nonneg) (fun τ => J.up (passedState τ)) out t o
  /-- The lower level's carried state at each upper step. -/
  lowerState : ℕ → lower.State
  lowerState_zero : lowerState 0 = c₁
  /-- The lower level's run at each upper step. -/
  run : ∀ t : Fin (T₂ + 1),
    lower.Run (lowerState t.val)
      (J.hand (predicted t.val) (predicted_nonneg t.val) (predicted_sum t.val)
        (lower.prior (lowerState t.val)))
  ascended : ∀ t : Fin (T₂ + 1), passedState t.val = lower.estimate (run t)
  carried : ∀ t : Fin (T₂ + 1), lowerState (t.val + 1) = lower.next (run t)

section TwoLevels

variable {S₂ O₂ U₂ S₁ O₁ U₁ : Type u} {T₂ T₁ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
  [Fintype S₁] [DecidableEq S₁] [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
  [Nonempty S₁] [Nonempty O₁]
  {L : Link O₂ S₁} {x₂ : Trial S₂ O₂ U₂ T₂} {c₁ : Concentrations S₁ O₁ U₁ T₁}
  {β₁ : PolicyTemperature} {hT₁ : 0 < T₁} {η : ℝ} {hη : 0 ≤ η}

/-- **A `DeepRun` is a run over a trial below, through the one-kind link.** -/
def DeepRun.toOver (R : DeepRun L x₂ c₁ β₁ hT₁ η hη) :
    DeepRunOver (Level.ofTrial β₁ hT₁ η hη) (L.join (S₂ := S₂)) x₂ c₁ where
  passedState := R.passedState
  out := R.out
  yields := R.yields
  predicted := R.predicted
  predicted_nonneg := R.predicted_nonneg
  predicted_sum := R.predicted_sum
  predicted_eq := R.predicted_eq
  lowerState := R.lower
  lowerState_zero := R.lower_zero
  run := R.run
  ascended := R.ascended
  carried := R.carried

/-- And conversely. -/
def DeepRunOver.toDeepRun
    (R : DeepRunOver (Level.ofTrial β₁ hT₁ η hη) (L.join (S₂ := S₂)) x₂ c₁) :
    DeepRun L x₂ c₁ β₁ hT₁ η hη where
  passedState := R.passedState
  out := R.out
  yields := R.yields
  predicted := R.predicted
  predicted_nonneg := R.predicted_nonneg
  predicted_sum := R.predicted_sum
  predicted_eq := R.predicted_eq
  lower := R.lowerState
  lower_zero := R.lowerState_zero
  run := R.run
  ascended := R.ascended
  carried := R.carried

end TwoLevels

/-! ## What is handed down is a prior -/

section Prior

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O] {T : ℕ}
  (x : Trial S O U T) {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω)

/-- The belief after reading up to step `t` depends only on what was read up
to step `t`. -/
theorem Trial.softBeliefUnder_congr_upTo (ξ ξ' : ℕ → Ω → ℝ) (π : Policy U T) (t : ℕ)
    (h : ∀ τ ≤ t, ξ τ = ξ' τ) :
    x.softBeliefUnder K hK ξ π t = x.softBeliefUnder K hK ξ' π t := by
  induction t with
  | zero => simp only [Trial.softBeliefUnder, h 0 le_rfl]
  | succ t ih =>
    simp only [Trial.softBeliefUnder]
    rw [ih fun τ hτ => h τ (Nat.le_succ_of_le hτ), h (t + 1) le_rfl]

theorem Trial.softStepFreeEnergy_congr_upTo (ξ ξ' : ℕ → Ω → ℝ) (π : Policy U T) (t : ℕ)
    (h : ∀ τ ≤ t, ξ τ = ξ' τ) :
    x.softStepFreeEnergy K hK ξ π t = x.softStepFreeEnergy K hK ξ' π t := by
  cases t with
  | zero =>
    simp only [Trial.softStepFreeEnergy]
    rw [x.softBeliefUnder_congr_upTo K hK ξ ξ' π 0 h, h 0 le_rfl]
  | succ t =>
    simp only [Trial.softStepFreeEnergy]
    rw [x.softBeliefUnder_congr_upTo K hK ξ ξ' π t fun τ hτ => h τ (Nat.le_succ_of_le hτ),
      x.softBeliefUnder_congr_upTo K hK ξ ξ' π (t + 1) h, h (t + 1) le_rfl]

theorem Trial.softFreeEnergy_congr_upTo (ξ ξ' : ℕ → Ω → ℝ) (π : Policy U T) (t : ℕ)
    (h : ∀ τ ≤ t, ξ τ = ξ' τ) :
    x.softFreeEnergy K hK ξ π t = x.softFreeEnergy K hK ξ' π t := by
  induction t with
  | zero =>
    simp only [Trial.softFreeEnergy]
    exact x.softStepFreeEnergy_congr_upTo K hK ξ ξ' π 0 h
  | succ t ih =>
    simp only [Trial.softFreeEnergy]
    rw [ih fun τ hτ => h τ (Nat.le_succ_of_le hτ),
      x.softStepFreeEnergy_congr_upTo K hK ξ ξ' π (t + 1) h]

variable [Fintype U]

/-- **The state predicted for step `t` depends only on what was read, and
on the results of the turns taken, before step `t`.** It is the upper
level's prior for that step. -/
theorem Trial.predictedStateAt_congr_before (ξ ξ' : ℕ → Ω → ℝ)
    (out out' : Fin T → TurnOutput U) (t : ℕ) (h : ∀ τ < t, ξ τ = ξ' τ)
    (hout : ∀ τ : Fin T, τ.val < t → out τ = out' τ) :
    x.predictedStateAt K hK ξ out t = x.predictedStateAt K hK ξ' out' t := by
  cases t with
  | zero => rfl
  | succ t =>
    have hle : ∀ τ ≤ t, ξ τ = ξ' τ := fun τ hτ => h τ (Nat.lt_succ_of_le hτ)
    have hb : ∀ π, x.softBeliefUnder K hK ξ π t = x.softBeliefUnder K hK ξ' π t :=
      fun π => x.softBeliefUnder_congr_upTo K hK ξ ξ' π t hle
    have hF : ∀ π, x.softFreeEnergy K hK ξ π t = x.softFreeEnergy K hK ξ' π t :=
      fun π => x.softFreeEnergy_congr_upTo K hK ξ ξ' π t hle
    have ho : ∀ ht : t < T, out ⟨t, ht⟩ = out' ⟨t, ht⟩ :=
      fun ht => hout ⟨t, ht⟩ (Nat.lt_succ_self t)
    funext s
    simp only [Trial.predictedStateAt, Trial.posteriorFrom, Trial.gFrom, Trial.softMass, hb, hF]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases ht : t < T
    · simp only [dif_pos ht, ho ht]
    · simp only [dif_neg ht]

/-- The outcome predicted for step `t` depends only on what was read, and on
the results of the turns taken, before step `t`. -/
theorem Trial.predictedOutcomeAt_congr_before (ξ ξ' : ℕ → Ω → ℝ)
    (out out' : Fin T → TurnOutput U) (t : ℕ) (h : ∀ τ < t, ξ τ = ξ' τ)
    (hout : ∀ τ : Fin T, τ.val < t → out τ = out' τ) (o : O) :
    x.predictedOutcomeAt K hK ξ out t o = x.predictedOutcomeAt K hK ξ' out' t o := by
  unfold Trial.predictedOutcomeAt
  rw [x.predictedStateAt_congr_before K hK ξ ξ' out out' t h hout]

end Prior

section PriorRun

variable {S₂ O₂ U₂ S₁ Ω : Type u} {T₂ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
  [Fintype S₁] [Fintype Ω]

/-- **What is handed down at a step does not depend on what is passed up at
that step or later.** Two runs of the same upper trial through the same
join, over any lower levels, that were passed the same and had the same
results at their turns **before** step `t`, predict the same for step `t`,
whatever they are passed, and whatever their turns yield, from `t` on. -/
theorem DeepRunOver.predicted_congr_before {lower lower' : Level S₁} {J : Join O₂ S₁ S₂ Ω}
    {x₂ : Trial S₂ O₂ U₂ T₂} {c₁ : lower.State} {c₁' : lower'.State}
    (R : DeepRunOver lower J x₂ c₁) (R' : DeepRunOver lower' J x₂ c₁') (t : ℕ) (ht : t ≤ T₂)
    (hout : ∀ τ : Fin T₂, τ.val < t → R.out τ = R'.out τ)
    (h : ∀ τ < t, R.passedState τ = R'.passedState τ) :
    R.predicted t = R'.predicted t := by
  funext o
  rw [R.predicted_eq t ht o, R'.predicted_eq t ht o]
  exact x₂.predictedOutcomeAt_congr_before _ _ _ _ R.out R'.out t
    (fun τ hτ => by simp only [h τ hτ]) hout o

end PriorRun

/-! ## Two levels joined are a level -/

section Stack

variable {S₂ O₂ U₂ S₁ Ω : Type u} {T₂ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂] [Fintype U₂] [DecidableEq U₂]
  [Fintype S₁] [Fintype Ω]

/-- What was passed up at the steps of the upper trial, and nothing after
them. -/
def DeepRunOver.passedTo {lower : Level S₁} {J : Join O₂ S₁ S₂ Ω} {x₂ : Trial S₂ O₂ U₂ T₂}
    {c₁ : lower.State} (R : DeepRunOver lower J x₂ c₁) (t : ℕ) (s : S₁) : ℝ :=
  if t < T₂ + 1 then R.passedState t s else 0

theorem DeepRunOver.passedTo_nonneg {lower : Level S₁} {J : Join O₂ S₁ S₂ Ω}
    {x₂ : Trial S₂ O₂ U₂ T₂} {c₁ : lower.State} (R : DeepRunOver lower J x₂ c₁) (t : ℕ)
    (s : S₁) : 0 ≤ R.passedTo t s := by
  unfold DeepRunOver.passedTo
  split_ifs with h
  · rw [R.ascended ⟨t, h⟩]
    exact lower.estimate_nonneg _ s
  · exact le_rfl

/-- **What the upper level of a pair supplies**: the state it carries, the
trial that state gives, the join to the level below, and what it learns from
what was passed up during a run. -/
structure Upper (S₂ O₂ U₂ S₁ Ω : Type u) (T₂ : ℕ) [Fintype S₂] [DecidableEq S₂]
    [Fintype O₂] [DecidableEq O₂] [Fintype S₁] where
  State : Type u
  trial : State → Trial S₂ O₂ U₂ T₂
  join : Join O₂ S₁ S₂ Ω
  learn : State → HandedDown S₂ → (X : ℕ → S₁ → ℝ) → (∀ t s, 0 ≤ X t s) → State

/-- The upper trial of a pair, started from the belief handed down to it. -/
def Upper.trialFrom (V : Upper S₂ O₂ U₂ S₁ Ω T₂) (c : V.State) (h : HandedDown S₂) :
    Trial S₂ O₂ U₂ T₂ :=
  (V.trial c).withInitial h.first.p h.first.nonneg h.first.sum_one

/-- **Two levels joined are a level**, over the upper level's states. It
carries the upper state and the lower level's state. A run is a run of the
upper trial over the lower level. It passes up the upper trial's estimate of
its own first state, smoothed and averaged over policies, read from the soft
inputs its turns read. It reports the upper trial's steps, and the sum of the
bottom-level steps of its lower runs. -/
noncomputable def Level.stack (lower : Level S₁) (V : Upper S₂ O₂ U₂ S₁ Ω T₂) : Level S₂ where
  State := V.State × lower.State
  prior := fun c => initialBeliefAsBelief (V.trial c.1).gen.model
  Run := fun c h => DeepRunOver lower V.join (V.trialFrom c.1 h) c.2
  estimate := fun {c} {h} R =>
    (V.trialFrom c.1 h).softStateEstimate (V.join.kernel (V.trialFrom c.1 h).gen.model.A)
      (V.join.kernel_nonneg _ (V.trialFrom c.1 h).gen.model.A_nonneg)
      (fun τ => V.join.up (R.passedState τ)) 0
  estimate_nonneg := fun {c} {h} _ s =>
    (V.trialFrom c.1 h).softStateEstimate_nonneg _
      (V.join.kernel_nonneg _ (V.trialFrom c.1 h).gen.model.A_nonneg) _ 0 s
  steps := fun _ => T₂ + 1
  totalSteps := fun R => ∑ t : Fin (T₂ + 1), lower.totalSteps (R.run t)
  next := fun {c} {h} R =>
    (V.learn c.1 h R.passedTo R.passedTo_nonneg, R.lowerState (T₂ + 1))

/-- **Counts with the one-kind link are an upper level.** Its learning is as
`DeepRun.learnUpper`: beliefs from what was passed up, read through `D`;
counts of `a` and `c` from `linkᵀ·X`. It learns from the trial started from
the belief handed down, which is the trial the run was of. (That the two are
equal on a `DeepRun` is not proved here.) -/
noncomputable def Upper.ofCounts [Nonempty S₂] [Nonempty O₂] [DecidableEq S₁] (L : Link O₂ S₁) (β : PolicyTemperature) (hT : 0 < T₂) (η : ℝ)
    (hη : 0 ≤ η) : Upper S₂ O₂ U₂ S₁ S₁ T₂ where
  State := Concentrations S₂ O₂ U₂ T₂
  trial := fun c => c.trial β hT
  join := L.join
  learn := fun c h X hX =>
    c.learnSoft ((c.trial β hT).withInitial h.first.p h.first.nonneg h.first.sum_one) η hη
      (L.kernel ((c.trial β hT).withInitial h.first.p h.first.nonneg
        h.first.sum_one).gen.model.A)
      (L.kernel_nonneg _ ((c.trial β hT).withInitial h.first.p h.first.nonneg
        h.first.sum_one).gen.model.A_nonneg)
      X (fun t => L.ascend (X t)) (fun t o => L.ascend_nonneg _ (hX t) o)

end Stack

/-! ## Any depth -/

section Tower

variable {S O U : Type u} {T : ℕ} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] [Nonempty S] [Nonempty O]
  (L : Link O S) (β : PolicyTemperature) (hT : 0 < T) (η : ℝ) (hη : 0 ≤ η)

/-- **A tower of `n + 1` levels**, each a trial of the same types and length
read from its own counts, each joined to the one below by the link `L`. -/
noncomputable def Level.tower : ℕ → Level S
  | 0 => Level.ofTrial (O₁ := O) (U₁ := U) (T₁ := T) β hT η hη
  | n + 1 => (Level.tower n).stack (Upper.ofCounts (U₂ := U) (T₂ := T) L β hT η hη)

/-- **A run of `n + 1` levels of length `T` takes `(T + 1)^(n + 1)` steps at
the bottom**: each level runs the one below it once at each of its own
`T + 1` steps. -/
theorem Level.tower_totalSteps : ∀ (n : ℕ) {c : (Level.tower (U := U) L β hT η hη n).State}
    {h : HandedDown S} (r : (Level.tower (U := U) L β hT η hη n).Run c h),
    (Level.tower (U := U) L β hT η hη n).totalSteps r = (T + 1) ^ (n + 1)
  | 0, _, _, _ => (pow_one _).symm
  | n + 1, _, _, r => by
    show ∑ t : Fin (T + 1), (Level.tower (U := U) L β hT η hη n).totalSteps (r.run t) = _
    rw [Finset.sum_congr rfl fun t _ => Level.tower_totalSteps n (r.run t)]
    simp [pow_succ, mul_comm]

/-- Every level of the tower itself takes `T + 1` steps in a run. -/
theorem Level.tower_steps : ∀ (n : ℕ) {c : (Level.tower (U := U) L β hT η hη n).State}
    {h : HandedDown S} (r : (Level.tower (U := U) L β hT η hη n).Run c h),
    (Level.tower (U := U) L β hT η hη n).steps r = T + 1
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => rfl

end Tower

end DarkTower.AIF
