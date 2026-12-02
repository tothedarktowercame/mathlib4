import DarkTower.WarMachine.DirichletLearning
import DarkTower.WarMachine.Proof2.TrajectoryAtCandidate

/-!
# The structure-learning trial at the counted, candidate-indexed model

Da Costa et al. 2020, equation (21) (`refs/dacosta2020.txt:949-953`):
`a_post = a_prior + Σ_{τ=1}^{T} o_τ ⊗ s_τ`, the structure-learning update the
machine accumulates over one trial.  `DirichletLearning.accumulate` states the
update over an abstract `Trial O S`; this module builds the trial from the
machine's own observations and its own candidate-model beliefs, and accumulates
at exactly that trial.

## Index convention

Tick `τ ∈ {1, …, T}` pairs the one-hot of the realised observation `obs τ`
with the belief `machineTrajectoryAtCandidate … τ`, the belief AFTER step
`τ − 1` has consumed `obs τ` (`machineTrajectory`'s step `n` consumes
`obs (n+1)`, so the step-`τ` belief is conditioned on `obs τ`).  This is the
existing convention of `TrajectoryAtCandidate`; no new indexing is introduced.

## Refusal

If any step's candidate-model trajectory is refused, the trial is refused with
that step's absence and the step index (`TrialAtCandidateAbsence.step τ cause`),
and no default belief is substituted; the accumulation is refused with the
trial's absence.
-/

namespace DarkTower.WarMachine.Proof2.TrialAtCandidate

open DarkTower.WarMachine
open DarkTower.WarMachine.Holes
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.CascadeTransition
open DarkTower.WarMachine.DirichletLearning
open DarkTower.WarMachine.Proof2.KernelAtCounts
open DarkTower.WarMachine.Proof2.MachineModelAtCandidate
open DarkTower.WarMachine.Proof2.BeliefStepAtMachine
open DarkTower.WarMachine.Proof2.ObservationAtMachine
open DarkTower.WarMachine.Proof2.BeliefAtMachine
open DarkTower.WarMachine.Proof2.TrajectoryAtCandidate

noncomputable section

variable {κ ι V U PolicyIndex : Type*} [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
  [LinearOrder U] [DecidableEq PolicyIndex]

/-- Why the trial (and so the accumulation) has no value: the candidate-model
trajectory at tick `tau` was refused, with the trajectory's own absence as the
cause. -/

inductive TrialAtCandidateAbsence (V PolicyIndex : Type*) where
  | step (tau : ℕ) (cause : StepAtCountsAbsence V PolicyIndex)

/-- The one-hot outcome vector of a realised observation. -/

def oneHotObs {O : Type*} [DecidableEq O] (oStar : O) : O → ℝ :=
  fun o => if o = oStar then 1 else 0

theorem oneHotObs_nonneg {O : Type*} [DecidableEq O] (oStar : O) (o : O) :
    0 ≤ oneHotObs oStar o := by
  simp only [oneHotObs]; split <;> norm_num

/-- A successful candidate-model trajectory belief is entrywise nonnegative,
inherited from `machineTrajectory_isDistribution`. -/
theorem machineTrajectoryAtCandidate_nonneg
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (n : ℕ) (μ : Finset V → ℝ)
    (h : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs n = .ok μ) :
    ∀ s, 0 ≤ μ s := by
  obtain ⟨k, _, ht⟩ := machineTrajectoryAtCandidate_eq records classOf kindOf M
    patternsOf inputsAt world obs n μ h
  exact (machineTrajectory_isDistribution (machineModel M k patternsOf)
    inputsAt world obs n μ ht).1

/-- **The trial the structure-learning update accumulates over.** Tick
`τ = 1, …, T` is the pair (one-hot of the realised `obs τ`, the
candidate-model belief after consuming it).  The first refused step refuses
the whole trial with that step's absence and index. -/
def machineTrialAtCandidate (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) : ℕ →
    Except (TrialAtCandidateAbsence V PolicyIndex) (Trial (Finset V) (Finset V))
  | 0 => .ok []
  | T + 1 =>
    match machineTrialAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs T with
    | .error a => .error a
    | .ok rest =>
      match machineTrajectoryAtCandidate records classOf kindOf M patternsOf
          inputsAt world obs (T + 1) with
      | .error a => .error (.step (T + 1) a)
      | .ok μ => .ok (rest ++ [(oneHotObs (obs (T + 1)), μ)])

/-- The empty trial. -/
theorem machineTrialAtCandidate_zero
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) :
    machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs 0 = .ok [] := rfl

/-- On the successful arm, a `T+1`-tick trial is the `T`-tick trial extended by
the tick of step `T+1`. -/
theorem machineTrialAtCandidate_succ_ok
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (T : ℕ) (t : Trial (Finset V) (Finset V))
    (h : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs (T + 1) = .ok t) :
    ∃ rest μ, machineTrialAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs T = .ok rest ∧
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs (T + 1) = .ok μ ∧
      t = rest ++ [(oneHotObs (obs (T + 1)), μ)] := by
  unfold machineTrialAtCandidate at h
  refine Except.casesOn
    (motive := fun r => machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = r → _)
    (machineTrialAtCandidate records classOf kindOf M patternsOf inputsAt world obs T)
    (fun a hrest => ?_) (fun rest hrest => ?_) rfl
  · simp only [hrest] at h; cases h
  · simp only [hrest] at h
    refine Except.casesOn
      (motive := fun m => machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs (T + 1) = m → _)
      (machineTrajectoryAtCandidate records classOf kindOf M patternsOf inputsAt world obs (T + 1))
      (fun a hμ => ?_) (fun μ hμ => ?_) rfl
    · simp only [hμ] at h; cases h
    · simp only [hμ, Except.ok.injEq] at h
      exact ⟨rest, μ, hrest, hμ, h.symm⟩

/-- Every tick of a successful trial has a nonnegative one-hot outcome vector
and a nonnegative candidate-model belief: `TrialNonneg`. -/
theorem machineTrialAtCandidate_nonneg
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (T : ℕ) (t : Trial (Finset V) (Finset V))
    (h : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = .ok t) :
    TrialNonneg t := by
  induction T generalizing t with
  | zero =>
    rw [machineTrialAtCandidate_zero] at h
    simp only [Except.ok.injEq] at h
    subst h
    intro p hp; cases hp
  | succ T ih =>
    obtain ⟨rest, μ, hrest, hμ, rfl⟩ := machineTrialAtCandidate_succ_ok
      records classOf kindOf M patternsOf inputsAt world obs T t h
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact ih rest hrest p hp
    · simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨fun o => oneHotObs_nonneg _ o,
        machineTrajectoryAtCandidate_nonneg records classOf kindOf M patternsOf
          inputsAt world obs (T + 1) μ hμ⟩

/-- A successful `T`-tick trial has length `T`. -/
theorem machineTrialAtCandidate_length
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (T : ℕ) (t : Trial (Finset V) (Finset V))
    (h : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = .ok t) :
    t.length = T := by
  induction T generalizing t with
  | zero =>
    rw [machineTrialAtCandidate_zero] at h
    simp only [Except.ok.injEq] at h
    subst h; rfl
  | succ T ih =>
    obtain ⟨rest, μ, hrest, -, rfl⟩ := machineTrialAtCandidate_succ_ok
      records classOf kindOf M patternsOf inputsAt world obs T t h
    simp [List.length_append, ih rest hrest]

/-- Tick `i` (zero-based) of a successful trial is exactly the pair (one-hot of
`obs (i+1)`, the successful candidate-model belief at step `i+1`). -/
theorem machineTrialAtCandidate_get
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (T : ℕ) (t : Trial (Finset V) (Finset V))
    (h : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = .ok t)
    (i : ℕ) (hi : i < t.length) :
    ∃ μ, machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs (i + 1) = .ok μ ∧
      t[i] = (oneHotObs (obs (i + 1)), μ) := by
  induction T generalizing t with
  | zero =>
    have ht : t = [] := by
      rw [machineTrialAtCandidate_zero] at h
      simpa only [Except.ok.injEq] using h.symm
    have hlen : t.length = 0 := by simp [ht]
    rw [hlen] at hi
    exact (Nat.not_lt_zero i hi).elim
  | succ T ihT =>
    obtain ⟨rest, μT, hrest, hμT, rfl⟩ := machineTrialAtCandidate_succ_ok
      records classOf kindOf M patternsOf inputsAt world obs T t h
    have hlen : rest.length = T := machineTrialAtCandidate_length
      records classOf kindOf M patternsOf inputsAt world obs T rest hrest
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hiT : i < T
    · have hi' : i < rest.length := by rw [hlen]; exact hiT
      obtain ⟨μ, hμ, hget⟩ := ihT rest hrest hi'
      exact ⟨μ, hμ, by rw [List.getElem_append_left hi']; exact hget⟩
    · have hiT' : i = T := by omega
      subst hiT'
      refine ⟨μT, hμT, ?_⟩
      rw [List.getElem_append_right hlen.le]
      simp

/-- **Eq. (21) at the machine's own trial**: `DirichletLearning.accumulate` of
the prior `a` over the trial built from the machine's observations and
candidate-model beliefs.  Refused when the trial is refused. -/
def machineAccumulateAtCandidate
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ) :
    Except (TrialAtCandidateAbsence V PolicyIndex)
      (DirichletParams (Finset V) (Finset V)) :=
  match h : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T with
  | .error ab => .error ab
  | .ok t => .ok (accumulate a t
      (machineTrialAtCandidate_nonneg records classOf kindOf M patternsOf
        inputsAt world obs T t h))

/-- On success the accumulation is `accumulate a` at the successful trial. -/
theorem machineAccumulateAtCandidate_eq
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (t : Trial (Finset V) (Finset V)) (b : DirichletParams (Finset V) (Finset V))
    (ht : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = .ok t)
    (hb : machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T = .ok b) :
    b = accumulate a t
      (machineTrialAtCandidate_nonneg records classOf kindOf M patternsOf
        inputsAt world obs T t ht) := by
  unfold machineAccumulateAtCandidate at hb
  split at hb
  · rename_i ab ht'
    rw [ht] at ht'; cases ht'
  · rename_i t' ht'
    rw [ht] at ht'
    simp only [Except.ok.injEq] at ht' hb
    subst ht'; exact hb.symm

/-- **The update as an equation in the machine's observations and beliefs.** On
success, the posterior concentration at `(o, s)` is the prior `a.conc o s` plus
the sum over ticks `τ = 1, …, T` of `(if o = obs τ then 1 else 0) * b_τ s`,
where `b_τ` is the successful candidate-model belief at step `τ`. -/
theorem machineAccumulateAtCandidate_conc
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (t : Trial (Finset V) (Finset V)) (b : DirichletParams (Finset V) (Finset V))
    (ht : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = .ok t)
    (hb : machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T = .ok b)
    (beliefs : ℕ → Finset V → ℝ)
    (hbeliefs : ∀ tau : Fin T, machineTrajectoryAtCandidate records classOf kindOf
      M patternsOf inputsAt world obs (tau.val + 1) = .ok (beliefs tau.val))
    (o s : Finset V) :
    b.conc o s = a.conc o s +
      ((List.finRange T).map fun tau =>
        (if o = obs (tau.val + 1) then (1 : ℝ) else 0) * beliefs tau.val s).sum := by
  have hbeq := machineAccumulateAtCandidate_eq records classOf kindOf M patternsOf
    inputsAt world obs a T t b ht hb
  have hlen : t.length = T := machineTrialAtCandidate_length
    records classOf kindOf M patternsOf inputsAt world obs T t ht
  have hmap : (t.map fun p => p.1 o * p.2 s) =
      (List.finRange T).map fun tau =>
        (if o = obs (tau.val + 1) then (1 : ℝ) else 0) * beliefs tau.val s := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      have hi : i < T := by simpa using hi2
      have hi1' : i < t.length := by simpa using hi1
      obtain ⟨μ, hμ, hget⟩ := machineTrialAtCandidate_get records classOf kindOf M
        patternsOf inputsAt world obs T t ht i hi1'
      have huniq : μ = beliefs i := by
        have hb' := hbeliefs ⟨i, hi⟩
        rw [hμ] at hb'
        simp only [Except.ok.injEq] at hb'
        exact hb'
      rw [List.getElem_map, hget, List.getElem_map, List.getElem_finRange]
      simp [oneHotObs, huniq]
  rw [hbeq, accumulate_conc, hmap]

/-- A refused trajectory step at any tick `τ ≤ T` refuses the whole trial. -/
theorem machineTrialAtCandidate_refused
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (tau T : ℕ) (a : StepAtCountsAbsence V PolicyIndex)
    (h1 : 1 ≤ tau) (h2 : tau ≤ T)
    (h : machineTrajectoryAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs tau = .error a) :
    ∃ ab, machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = .error ab := by
  induction T with
  | zero => omega
  | succ T ih =>
    rcases Nat.lt_or_ge tau (T + 1) with hlt | hge
    · obtain ⟨ab, hab⟩ := ih (Nat.lt_succ_iff.mp hlt)
      exact ⟨ab, by simp [machineTrialAtCandidate, hab]⟩
    · have htau : tau = T + 1 := by omega
      subst htau
      cases hrest : machineTrialAtCandidate records classOf kindOf M patternsOf
          inputsAt world obs T with
      | error ab => exact ⟨ab, by simp [machineTrialAtCandidate, hrest]⟩
      | ok rest =>
        exact ⟨.step (T + 1) a, by simp [machineTrialAtCandidate, hrest, h]⟩

/-- A refused trial's absence carries the index and the cause of an actually
refused trajectory step. -/
theorem machineTrialAtCandidate_error_step
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V) (T : ℕ) (ab : TrialAtCandidateAbsence V PolicyIndex)
    (h : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = .error ab) :
    ∃ tau a, 1 ≤ tau ∧ tau ≤ T ∧ ab = .step tau a ∧
      machineTrajectoryAtCandidate records classOf kindOf M patternsOf
        inputsAt world obs tau = .error a := by
  induction T generalizing ab with
  | zero => rw [machineTrialAtCandidate_zero] at h; cases h
  | succ T ih =>
    unfold machineTrialAtCandidate at h
    split at h
    · rename_i a' hrest
      simp only [Except.error.injEq] at h
      subst h
      obtain ⟨tau, a, h1, h2, hab, herr⟩ := ih _ hrest
      exact ⟨tau, a, h1, Nat.le_succ_of_le h2, hab, herr⟩
    · rename_i rest hrest
      split at h
      · rename_i a' ha'
        simp only [Except.error.injEq] at h
        exact ⟨T + 1, a', Nat.le_add_left 1 _, le_rfl, h.symm, ha'⟩
      · cases h

/-- A refused trial refuses the accumulation with the trial's own absence. -/
theorem machineAccumulateAtCandidate_refused
    (records : List (AdjudicationCounts.Record κ V))
    (classOf : V → κ) (kindOf : κ → AdjudicationCounts.ClassKind)
    (M : ForwardModel (Finset V) (Finset V) U)
    (patternsOf : U → ι → InterpretedPattern V)
    (inputsAt : ℕ → (Finset V → ℝ) → PolicyInputs PolicyIndex U)
    (world obs : ℕ → Finset V)
    (a : DirichletParams (Finset V) (Finset V)) (T : ℕ)
    (ab : TrialAtCandidateAbsence V PolicyIndex)
    (h : machineTrialAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs T = .error ab) :
    machineAccumulateAtCandidate records classOf kindOf M patternsOf
      inputsAt world obs a T = .error ab := by
  unfold machineAccumulateAtCandidate
  split
  · rename_i a' h'
    rw [h] at h'
    cases h'
    rfl
  · rename_i t' h'
    rw [h] at h'
    cases h'

/-- **Not idle**: two one-tick trials whose observations differ accumulate to
different posteriors whenever the shared state belief is positive at some
state — the accumulated concentration at the first observation's cell moves by
the belief mass there while the other's does not. This is the one-tick case of
`machineTrialAtCandidate`'s tick construction (`oneHotObs` paired with a
belief), so distinct observation sequences genuinely give distinct accumulated
concentrations. -/
theorem accumulate_onehot_ne_of_obs_ne {O S : Type*} [DecidableEq O]
    (a : DirichletParams O S) (o1 o2 : O) (β : S → ℝ)
    (hβ : ∀ s, 0 ≤ β s) (s : S) (hs : 0 < β s) (hne : o1 ≠ o2) :
    accumulate a [(oneHotObs o1, β)]
        (by intro p hp; simp only [List.mem_singleton] at hp; subst hp
            exact ⟨fun o => oneHotObs_nonneg _ o, hβ⟩) ≠
      accumulate a [(oneHotObs o2, β)]
        (by intro p hp; simp only [List.mem_singleton] at hp; subst hp
            exact ⟨fun o => oneHotObs_nonneg _ o, hβ⟩) := by
  intro hcontra
  have hn1 : TrialNonneg [(oneHotObs o1, β)] := fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨fun o => oneHotObs_nonneg _ o, hβ⟩
  have hn2 : TrialNonneg [(oneHotObs o2, β)] := fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨fun o => oneHotObs_nonneg _ o, hβ⟩
  have h1 := accumulate_conc a [(oneHotObs o1, β)] hn1 o1 s
  have h2 := accumulate_conc a [(oneHotObs o2, β)] hn2 o1 s
  rw [hcontra] at h1
  rw [h2] at h1
  simp [oneHotObs, hne] at h1
  linarith

end

#print axioms TrialAtCandidateAbsence
#print axioms oneHotObs
#print axioms oneHotObs_nonneg
#print axioms machineTrajectoryAtCandidate_nonneg
#print axioms machineTrialAtCandidate
#print axioms machineTrialAtCandidate_zero
#print axioms machineTrialAtCandidate_succ_ok
#print axioms machineTrialAtCandidate_nonneg
#print axioms machineTrialAtCandidate_length
#print axioms machineTrialAtCandidate_get
#print axioms machineAccumulateAtCandidate
#print axioms machineAccumulateAtCandidate_eq
#print axioms machineAccumulateAtCandidate_conc
#print axioms machineTrialAtCandidate_refused
#print axioms machineTrialAtCandidate_error_step
#print axioms machineAccumulateAtCandidate_refused
#print axioms accumulate_onehot_ne_of_obs_ne

end DarkTower.WarMachine.Proof2.TrialAtCandidate
