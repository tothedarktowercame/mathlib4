import DarkTower.AIF.SoftTrialRecordOfRun

/-!
# Every run of several levels has a valid record

Diagram queue DQ11 (`futon2 wm-defproject.clj`); design read by claude-11
(whistles r45 Q3, r48, r49, 2026-12-14; Joe 2026-12-14: "we need to
eventually get to three levels"). `Levels` builds a level from a trial and a
level from a level stacked under an upper trial; `RunRecord` has the matching
records (`RecLevel.ofTrial`, `RecLevel.stack`). This module ties the two: the
runs of a level have records, and the tie is kept by stacking.

* `LevelRecorded lv rl`: **the runs of level `lv` have records in `rl`.**
  What is asked of a run (`Ok`); which records are a run's (`Records`); every
  run that is `Ok` has one (`exists_records`; without it the tie would hold of
  the empty relation, r48 Q2); a record of an `Ok` run is valid at tolerance
  0; it says the run was handed what it was handed and passed up what it
  passed up; and it carries to the record of a run started from what the
  first left.
* `LevelRecorded.ofForgettingTrial`: **the base.** A trial read from counts
  that stops on a test and forgets between runs, with the trial record
  (`TrialRecordOfRun.runRecord_valid`). Asked of a run: some policy has
  positive habit.
* `LevelRecorded.stack`: **the step.** If the lower level is recorded, the
  level stacked on it (`Level.stackStopping` with
  `StoppingUpper.ofForgettingCounts`) is recorded by `RecLevel.stack`. Asked
  of a run: the upper trial never loses every policy (`SoftLive`), and every
  lower run meets what is asked of it.
* `LevelRecorded.tower`, `Level.towerForgetting_exists_valid`: any depth, by
  the step applied once per level.
* `LevelRecorded.three`, `Level.threeForgetting_exists_valid`: **three
  levels**, each with its own sizes, rates, link and test: every run that
  meets what is asked has a valid `ThreeLevelRecord`. It is the step applied
  twice.

## What the step is proved from

* the upper record: `SoftTrialRecordOfRun.softRunRecord_valid`, with the
  kernel, the stream and the learning vectors given explicitly (r48 Q5): the
  link's kernel on the upper likelihood, what the lower runs passed up, and
  the link applied to what was passed up (`Concentrations.upperRecord`);
* descent: the record's handed-down prediction is the run's
  (`StoppedDeepRunOver.predicted_eq`, `softRunRecord_handedFirst`,
  `softRunRecord_handedDown`), and the lower record says it was handed the
  link applied to it (the lower level's `handed`);
* ascent: the lower level's `passed` and `StoppedDeepRunOver.ascended`;
* the carry between lower runs: the lower level's `carries` and
  `StoppedDeepRunOver.carried`;
* the carry between runs of the stack: learning reads nothing passed up after
  the stop (`stack_learn_eq_after`), so the counts the level carries are the
  upper record's counts after.

## What is asked of a run, and when it holds

* `Concentrations.stackOk_of_link` (r49 Q3): if every lower state has a
  positive entry in some row of the link, the link's kernel on a likelihood
  read from counts is positive, no policy is ever ruled out
  (`Trial.softBeliefUnder_isSome_of_pos`), and `SoftLive` follows from a
  policy of positive habit. For a link with a zero column `SoftLive` stays a
  hypothesis on the run.
* `runRecord_D_of_prior`, `softRunRecord_D_of_prior` (r49 Q6): a level's
  record always has its first-state belief handed down, so `model_D` is not
  asked of it; where what is handed down is the counts' own prior, as at the
  topmost level, every step's `D` is the first-state counts normalised.

## From the starting counts (r50)

* `LevelRecorded.Kept`: a condition on the state a run starts from that
  gives what is asked of every run from it and holds again of the state the
  run leaves. Base (`ofForgettingTrial_kept`): some policy has positive habit
  (`Concentrations.next_habit_pos`). Stack over a link with no zero column
  (`Kept.stack`): that for the upper counts, and the lower condition.
* `LevelRecorded.exists_topValid`, `RecLevel.TopValid`: a run of the topmost
  level started from the level's own prior has a record that also says its
  handed belief is its own first-state counts normalised. `Valid` alone does
  not say so.
* `Level.threeForgetting_exists_topValid`: **three levels from their starting
  counts.** If neither link has a zero column and each of the three count
  sets gives some policy positive habit, every run started from the top
  level's own prior has a `ThreeLevelRecord` that is valid as the top of a
  tower.

## Declared

* For a link with a zero column what is asked is asked of each run, and of
  each lower run inside it; it is not derived from the starting counts.
* `Level.threeForgetting_exists_topValid` is for a run started from the top
  level's own prior. The tower of any depth has no such corollary written.
* The rational check of level records, with the top-level clause, is
  `RationalCheckLevels` (`QRecLevel.checkTop`).
* The theorems are about every run. They do not show that a run exists.
* No worked record shows `TopValid` refusing a record that `Valid` accepts:
  that needs two states (with one state every distribution is the counts'
  prior), and the worked records have one.
* The stopping test of every level has the form `f estimate ≤ χ`; `Levels`
  allows any predicate.
* The join in this module is the one-kind link. `KindsLevelRecordOfRun`
  supplies the per-kind upper record, its linked kind and outside kinds;
  `RationalCheckKindsStack` checks that coupling over rational records.
* A run's record is not unique: results for the turns not taken are chosen
  (`Trial.Stopped.exists_agrees`), and a stack's record holds one record per
  lower run, chosen among that run's records.
* The tower has the same sizes, rates, link and test at every level;
  `LevelRecorded.three` does not.
-/

namespace DarkTower.AIF

open scoped BigOperators
open DarkTower.WarMachine
open DarkTower.WarMachine.PolicyRollout
open DarkTower.WarMachine.PolicyHorizon
open DarkTower.WarMachine.PolicyPrecision DarkTower.WarMachine.PolicySelection
open DarkTower.WarMachine.ExactBeliefTrajectory

set_option linter.unusedSectionVars false

/-! ## A positive kernel rules no policy out -/

section Positive

variable {S : Type*} [Fintype S] [DecidableEq S] {Ω : Type*} [Fintype Ω]

/-- A soft vector read through a kernel with positive entries has positive
likelihood in every state. -/
theorem softLikelihood_pos (K : S → Ω → ℝ) (hK : ∀ s ω, 0 < K s ω) (ξ : Ω → ℝ) (s : S) :
    0 < softLikelihood K ξ s :=
  Finset.prod_pos fun ω _ => Real.rpow_pos_of_pos (hK s ω) _

/-- An update on a soft vector with positive likelihood in every state is
never refused. -/
theorem softBayes_isSome_of_pos (K : S → Ω → ℝ) (hK : ∀ s ω, 0 ≤ K s ω) (B : S → S → ℝ)
    (hB : ∀ s s', 0 ≤ B s s') (hB1 : ∀ s, ∑ s', B s s' = 1) (ξ : Ω → ℝ)
    (hpos : ∀ s, 0 < softLikelihood K ξ s) (b : Belief S) :
    (softBayes K hK B hB ξ b).isSome := by
  have h := softBayes_p K hK B hB ξ b
  have hne : softEvidence K ξ (predictedState B b.p) ≠ 0 := by
    obtain ⟨z, hz⟩ := exists_pos_of_sum_one (predictedState_nonneg B b.p hB b.nonneg)
      (predictedState_sum B b.p hB1 b.sum_one)
    exact (Finset.sum_pos' (fun y _ => mul_nonneg (hpos y).le
      (predictedState_nonneg B b.p hB b.nonneg y))
      ⟨z, Finset.mem_univ _, mul_pos (hpos z) hz⟩).ne'
  unfold softUpdate at h
  rw [if_neg hne] at h
  cases hb : softBayes K hK B hB ξ b with
  | none => rw [hb] at h; simp at h
  | some q => rfl

end Positive

namespace Trial

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  {T : ℕ} (x : Trial S O U T) {Ω : Type*} [Fintype Ω] (K : S → Ω → ℝ)
  (hK : ∀ s ω, 0 ≤ K s ω) (ξ : ℕ → Ω → ℝ)

/-- **Read through a kernel with positive entries, every policy has a belief
at every step.** -/
theorem softBeliefUnder_isSome_of_pos (hpos : ∀ s ω, 0 < K s ω) (π : Policy U T) :
    ∀ t, (x.softBeliefUnder K hK ξ π t).isSome
  | 0 => softBayes_isSome_of_pos K hK noTransition noTransition_nonneg
      (fun s => by simp [noTransition]) (ξ 0) (softLikelihood_pos K hpos (ξ 0)) _
  | t + 1 => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (softBeliefUnder_isSome_of_pos hpos π t)
    rw [x.softBeliefUnder_succ K hK ξ π t hb]
    exact softBayes_isSome_of_pos K hK _ _ (x.gen.model.B_rowsum _) _
      (softLikelihood_pos K hpos _) _

variable [Fintype U] [DecidableEq U]

/-- **Results for the turns not taken exist**: given any one result, a
stopped run has results for all its planned turns that agree with it on the
turns taken. -/
theorem Stopped.exists_agrees {x : Trial S O U T} {K : S → Ω → ℝ} {hK : ∀ s ω, 0 ≤ K s ω}
    {ξ : ℕ → Ω → ℝ} {test : (S → ℝ) → Prop} (h : x.Stopped K hK ξ test)
    (d : TurnOutput U) : ∃ out : Fin T → TurnOutput U, h.Agrees out :=
  ⟨fun t => if ht : t.val < h.stop then h.turn t.val ht else d, fun t ht => by
    simp only [dif_pos ht]⟩

end Trial

/-- **A link with no zero column has a positive kernel on a positive
likelihood**: if every lower state has a positive entry in some row of the
link. -/
theorem Link.kernel_pos {O₂ S₁ : Type*} [Fintype O₂] [Fintype S₁] (L : Link O₂ S₁)
    (hL : ∀ s₁, ∃ o, 0 < L.toState o s₁) {S₂ : Type*} (A : S₂ → O₂ → ℝ)
    (hA : ∀ s o, 0 < A s o) (s₂ : S₂) (s₁ : S₁) : 0 < L.kernel A s₂ s₁ := by
  obtain ⟨o, ho⟩ := hL s₁
  exact Finset.sum_pos' (fun o' _ => mul_nonneg (L.nonneg o' s₁) (hA s₂ o').le)
    ⟨o, Finset.mem_univ _, mul_pos ho (hA s₂ o)⟩

/-! ## The tie between the runs of a level and their records -/

/-- **The runs of a level have records.** `Ok` is what is asked of a run
(that no step loses every policy); `Records` relates a run to its records.
Every run that is `Ok` has a record; a record of an `Ok` run is valid,
exactly; it says the run was handed what the run was handed, and passed up
what the run passed up; and the record of a run carries to the record of a
run that starts from what the first left. -/
structure LevelRecorded {nS : ℕ} (lv : Level (Fin nS)) (rl : RecLevel nS) where
  Ok : ∀ {c : lv.State} {h : HandedDown (Fin nS)}, lv.Run c h → Prop
  Records : ∀ {c : lv.State} {h : HandedDown (Fin nS)}, lv.Run c h → rl.Rec → Prop
  exists_records : ∀ {c h} (r : lv.Run c h), Ok r → ∃ R, Records r R
  valid : ∀ {c h} (r : lv.Run c h) (R : rl.Rec), Records r R → Ok r → rl.Valid R 0
  handed : ∀ {c h} (r : lv.Run c h) (R : rl.Rec), Records r R → rl.handed R = some h.first.p
  passed : ∀ {c h} (r : lv.Run c h) (R : rl.Rec), Records r R →
    rl.passed R = some (lv.estimate r)
  /-- The level's own first-state belief is the record's first-state counts
  normalised. -/
  prior_counts : ∀ {c h} (r : lv.Run c h) (R : rl.Rec), Records r R →
    ∀ s, (lv.prior c).p s = rl.dCounts R s / ∑ s', rl.dCounts R s'
  carries : ∀ {c h c' h'} (r : lv.Run c h) (r' : lv.Run c' h') (R R' : rl.Rec),
    c' = lv.next r → Records r R → Records r' R' → rl.Carries R R'

/-- **Every run that meets what is asked of it has a valid record.** -/
theorem LevelRecorded.exists_valid {nS : ℕ} {lv : Level (Fin nS)} {rl : RecLevel nS}
    (W : LevelRecorded lv rl) {c : lv.State} {h : HandedDown (Fin nS)} (r : lv.Run c h)
    (hOk : W.Ok r) : ∃ R, W.Records r R ∧ rl.Valid R 0 := by
  obtain ⟨R, hR⟩ := W.exists_records r hOk
  exact ⟨R, hR, W.valid r R hR hOk⟩

/-- **A run of the topmost level, started from the level's own prior, has a
record that is valid as the top of a tower**: its handed belief is its own
first-state counts normalised. -/
theorem LevelRecorded.exists_topValid {nS : ℕ} {lv : Level (Fin nS)} {rl : RecLevel nS}
    (W : LevelRecorded lv rl) {c : lv.State} (r : lv.Run c ⟨lv.prior c⟩) (hOk : W.Ok r) :
    ∃ R, W.Records r R ∧ rl.TopValid R 0 := by
  obtain ⟨R, hR⟩ := W.exists_records r hOk
  refine ⟨R, hR, W.valid r R hR hOk, Or.inr ⟨_, W.handed r R hR, fun s => ?_⟩⟩
  rw [W.prior_counts r R hR s]
  simp

/-- **What is asked of a level's runs follows from its carried state and is
kept** (claude-11, whistle r50 Q7): a condition on the state a run starts
from that gives what is asked of every run from it, and holds again of the
state the run leaves. -/
structure LevelRecorded.Kept {nS : ℕ} {lv : Level (Fin nS)} {rl : RecLevel nS}
    (W : LevelRecorded lv rl) where
  Good : lv.State → Prop
  ok_of_good : ∀ {c h} (r : lv.Run c h), Good c → W.Ok r
  good_next : ∀ {c h} (r : lv.Run c h), Good c → Good (lv.next r)

/-! ## The base: a trial that stops and forgets -/

section Base

variable {nP nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (pol : Fin nP ≃ Policy (Fin nU) H) (β : PolicyTemperature) (hT : 0 < H) (η : ℝ)
  (hη : 0 ≤ η) (ρ : ForgetRates) (f : (Fin nS → ℝ) → ℝ) (χ : ℝ)

namespace Concentrations

variable (c : Concentrations (Fin nS) (Fin nO) (Fin nU) H) (h : HandedDown (Fin nS))
  (r : StoppedRun (c.trialOf β hT (some h)) fun p => f p ≤ χ)

/-- The records of a run of the base level: its `runRecord`, for results of
the planned turns that agree with the run. -/
def BaseRecords (R : TrialRecord nP nS nO nU H) : Prop :=
  ∃ out : Fin H → TurnOutput (Fin nU), r.halt.Agrees out ∧
    R = c.runRecord β hT pol r out ρ η hη

/-- **The counts the level carries to its next run are the record's counts
after.** -/
theorem runAfter_eq_next :
    c.runAfter β hT r ρ η hη = (c.forget ρ).learnFromStopped η hη r := rfl

/-- **What the level passes up is the record's end-of-run estimate of step
0.** -/
theorem runRecord_passed (out : Fin H → TurnOutput (Fin nU)) :
    (c.runRecord β hT pol r out ρ η hη).smoothed 0 = some r.halt.estimate := by
  show (if (0 : Fin (H + 1)).val ≤ r.halt.stop then some (c.runEstimate β hT r 0) else none) = _
  simp only [Fin.val_zero, Nat.zero_le, if_true]
  rfl

/-- The base record always has its first-state belief handed down. -/
theorem runRecord_handed (out : Fin H → TurnOutput (Fin nU)) :
    (c.runRecord β hT pol r out ρ η hη).dHanded = some h.first.p := rfl

include pol in
theorem baseRecords_exists (hE : ∃ π, 0 < c.e.weight π) :
    ∃ R, c.BaseRecords pol β hT η hη ρ f χ h r R := by
  obtain ⟨π, -⟩ := hE
  obtain ⟨out, hout⟩ := r.halt.exists_agrees ⟨β, π ⟨0, hT⟩⟩
  exact ⟨_, out, hout, rfl⟩

/-- **At the topmost level what is handed down is the counts' own prior, and
then every step's `D` is the first-state counts normalised**: the tie to the
counts that `model_D` asks of a run started from its own counts. -/
theorem runRecord_D_of_prior (out : Fin H → TurnOutput (Fin nU))
    (hh : h.first = initialBeliefAsBelief (c.trial β hT).gen.model)
    (t : Fin (H + 1)) (r' : StepRecord nP nS nO nU H)
    (hr : (c.runRecord β hT pol r out ρ η hη).step t = some r') (s : Fin nS) :
    r'.D s = c.d s / ∑ s', c.d s' := by
  obtain ⟨-, rfl⟩ := c.eq_of_runRecord_step β hT pol r out ρ η hη hr
  obtain ⟨β', act, handed, e⟩ := c.runStep_eq β hT pol r out t
  rw [e]
  show h.first.p s = _
  rw [hh]
  rfl

end Concentrations

/-- **The base level is recorded**: a trial read from counts that stops on a
test `f estimate ≤ χ` and forgets between runs, with the trial record. What
is asked of a run is that some policy has positive habit. -/
noncomputable def LevelRecorded.ofForgettingTrial :
    LevelRecorded (Level.ofForgettingTrial (S := Fin nS) (O := Fin nO) (U := Fin nU) (T := H)
      β hT η hη ρ fun p => f p ≤ χ) (RecLevel.ofTrial nP nS nO nU H) where
  Ok := fun {c} {_} _ => ∃ π, 0 < (Concentrations.e c).weight π
  Records := fun {c} {h} r R => Concentrations.BaseRecords pol β hT η hη ρ f χ c h r R
  exists_records := fun {c} {h} r hOk =>
    Concentrations.baseRecords_exists pol β hT η hη ρ f χ c h r hOk
  valid := fun {c} {h} r R hR hOk => by
    obtain ⟨out, hout, rfl⟩ := hR
    exact Concentrations.runRecord_valid (hd := some h) (f := f) (χ := χ) c β hT pol r out ρ η hη
      hout hOk
  handed := fun {c} {h} r R hR => by
    obtain ⟨out, hout, rfl⟩ := hR
    rfl
  passed := fun {c} {h} r R hR => by
    obtain ⟨out, hout, rfl⟩ := hR
    exact Concentrations.runRecord_passed pol β hT η hη ρ f χ c h r out
  prior_counts := fun {c} {h} r R hR s => by
    obtain ⟨out, hout, rfl⟩ := hR
    rfl
  carries := fun {c} {h} {c'} {h'} r r' R R' hc hR hR' => by
    obtain ⟨out, hout, rfl⟩ := hR
    obtain ⟨out', hout', rfl⟩ := hR'
    subst hc
    exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

end Base

/-! ## What a soft run's record says was handed down -/

namespace Concentrations

variable {nP nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (c : Concentrations (Fin nS) (Fin nO) (Fin nU) H) (β : PolicyTemperature) (hT : 0 < H)
  {hd : Option (HandedDown (Fin nS))}
  (pol : Fin nP ≃ Policy (Fin nU) H) {nΩ : ℕ} {K : Fin nS → Fin nΩ → ℝ}
  {hK : ∀ s ω, 0 ≤ K s ω} {ξ : ℕ → Fin nΩ → ℝ} {f : (Fin nS → ℝ) → ℝ} {χ : ℝ}
  (h : (c.trialOf β hT hd).Stopped K hK ξ fun p => f p ≤ χ)
  (ℓ : ℕ → Fin nO → ℝ) (hℓ : ∀ t o, 0 ≤ ℓ t o)
  (out : Fin H → TurnOutput (Fin nU)) (ρ : ForgetRates) (η : ℝ) (hη : 0 ≤ η)

/-- Before the first step the record hands down the prediction for step 0. -/
theorem softRunRecord_handedFirst (t : Fin (H + 1)) (h0 : t.val = 0) :
    ((c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).step t).bind (fun r => r.handedFirst) =
      some fun o => (c.trialOf β hT hd).predictedOutcomeAt K hK ξ out 0 o := by
  show (if t.val ≤ h.stop then some (c.softRunStep β hT pol h out t) else none).bind _ = _
  rw [if_pos (by omega)]
  obtain ⟨β', act, handed, e⟩ := c.softRunStep_eq β hT pol h out t
  rw [e]
  show (if t.val = 0 then some _ else none) = _
  rw [if_pos h0]
  rfl

/-- At a turn the record hands down the prediction for the next step. -/
theorem softRunRecord_handedDown (t : Fin (H + 1)) (ht : t.val < h.stop) :
    ((c.softRunRecord β hT pol h ℓ hℓ out ρ η hη).step t).bind (fun r => r.handedDown) =
      some fun o => (c.trialOf β hT hd).predictedOutcomeAt K hK ξ out (t.val + 1) o := by
  show (if t.val ≤ h.stop then some (c.softRunStep β hT pol h out t) else none).bind _ = _
  rw [if_pos ht.le]
  unfold softRunStep
  rw [dif_pos ht]
  rfl

/-- **At the topmost level of a stack what is handed down is the counts' own
prior, and then every step's `D` is the first-state counts normalised.** -/
theorem softRunRecord_D_of_prior {h₀ : HandedDown (Fin nS)}
    (hs : (c.trialOf β hT (some h₀)).Stopped K hK ξ fun p => f p ≤ χ)
    (hh : h₀.first = initialBeliefAsBelief (c.trial β hT).gen.model)
    (t : Fin (H + 1)) (r' : StepRecord nP nS nO nU H)
    (hr : (c.softRunRecord β hT pol hs ℓ hℓ out ρ η hη).step t = some r') (s : Fin nS) :
    r'.D s = c.d s / ∑ s', c.d s' := by
  obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol hs ℓ hℓ out ρ η hη hr
  obtain ⟨β', act, handed, e⟩ := c.softRunStep_eq β hT pol hs out t
  rw [e]
  show h₀.first.p s = _
  rw [hh]
  rfl

end Concentrations

/-! ## The step: a level stacked on a recorded level -/

section Stack

variable {nS₁ : ℕ} {lower : Level (Fin nS₁)} {rl : RecLevel nS₁} (W : LevelRecorded lower rl)
  {nP nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (pol : Fin nP ≃ Policy (Fin nU) H) (L : Link (Fin nO) (Fin nS₁))
  (β : PolicyTemperature) (hT : 0 < H) (η : ℝ) (hη : 0 ≤ η) (ρ : ForgetRates)
  (f : (Fin nS → ℝ) → ℝ) (χ : ℝ)

namespace Concentrations

variable (c : Concentrations (Fin nS) (Fin nO) (Fin nU) H) (h : HandedDown (Fin nS))
  {c₁ : lower.State}
  (R : StoppedDeepRunOver lower (L.join (S₂ := Fin nS)) (c.trialOf β hT (some h)) c₁
    fun p => f p ≤ χ)

/-- **The upper trial's record in a stack**: the soft run record of the upper
trial, read through the link's kernel on the upper likelihood, on what the
lower runs passed up, learning from the link applied to what was passed up. -/
noncomputable def upperRecord (out : Fin H → TurnOutput (Fin nU)) :
    TrialRecord nP nS nO nU H :=
  c.softRunRecord β hT (hd := some h) pol R.halt (fun t => L.ascend (R.passedTo t))
    (fun t o => L.ascend_nonneg _ (R.passedTo_nonneg t) o) out ρ η hη

/-- What is asked of a run of the stack: the upper trial never loses every
policy, and every lower run meets what is asked of it. -/
def StackOk : Prop :=
  c.SoftLive β hT pol R.halt ∧ ∀ t (ht : t ≤ R.halt.stop), W.Ok (R.run t ht)

/-- **The records of a run of the stack.** -/
def StackRecords (S : StackRecord rl nP nS nO nU H) : Prop :=
  ∃ out : Fin H → TurnOutput (Fin nU), R.halt.Agrees out ∧
    S.upper = c.upperRecord pol L β hT η hη ρ f χ h R out ∧
    S.link = L.toState ∧
    (∀ t : Fin (H + 1), S.passed t =
      if t.val ≤ R.halt.stop then some (R.passedState t.val) else none) ∧
    (∀ (t : Fin (H + 1)) (ht : t.val ≤ R.halt.stop),
      ∃ Lr, S.lower t = some Lr ∧ W.Records (R.run t.val ht) Lr) ∧
    ∀ t : Fin (H + 1), R.halt.stop < t.val → S.lower t = none

variable {W pol L β hT η hη ρ f χ c h R}

/-- A lower record stored in a record of the stack records the lower run of
that upper step. -/
theorem StackRecords.lower_records {S : StackRecord rl nP nS nO nU H}
    (hS : c.StackRecords W pol L β hT η hη ρ f χ h R S) {t : Fin (H + 1)} {Lr : rl.Rec}
    (hl : S.lower t = some Lr) : ∃ ht : t.val ≤ R.halt.stop, W.Records (R.run t.val ht) Lr := by
  obtain ⟨out, hout, hup, hlink, hpass, hlow, hnone⟩ := hS
  by_cases ht : t.val ≤ R.halt.stop
  · obtain ⟨Lr0, e, hrec⟩ := hlow t ht
    rw [e] at hl
    obtain rfl := Option.some.inj hl
    exact ⟨ht, hrec⟩
  · rw [hnone t (Nat.lt_of_not_le ht)] at hl
    cases hl

/-- **A record of the stack exists for every run that meets what is asked**:
results for the turns not taken exist, and each lower run has a record. -/
theorem stackRecords_exists (hOk : c.StackOk W pol L β hT f χ h R) :
    ∃ S, c.StackRecords W pol L β hT η hη ρ f χ h R S := by
  obtain ⟨p, -, -⟩ := hOk.1 0 (Nat.zero_le _)
  obtain ⟨out, hout⟩ := R.halt.exists_agrees ⟨β, pol p ⟨0, hT⟩⟩
  classical
  refine ⟨{ upper := c.upperRecord pol L β hT η hη ρ f χ h R out
            lower := fun t => if ht : t.val ≤ R.halt.stop then
              some (Classical.choose (W.exists_records (R.run t.val ht) (hOk.2 t.val ht)))
              else none
            link := L.toState
            passed := fun t => if t.val ≤ R.halt.stop then some (R.passedState t.val)
              else none }, out, hout, rfl, rfl, fun _ => rfl, fun t ht => ?_, fun t ht => ?_⟩
  · exact ⟨_, dif_pos ht, Classical.choose_spec
      (W.exists_records (R.run t.val ht) (hOk.2 t.val ht))⟩
  · exact dif_neg (Nat.not_le_of_lt ht)

/-- What the upper level handed down for an upper step run is its prediction
for that step. -/
theorem StackRecords.handedFor {S : StackRecord rl nP nS nO nU H}
    {out : Fin H → TurnOutput (Fin nU)} (hout : R.halt.Agrees out)
    (hup : S.upper = c.upperRecord pol L β hT η hη ρ f χ h R out) (t : Fin (H + 1))
    (ht : t.val ≤ R.halt.stop) :
    S.handedFor t = some fun o => R.predicted t.val o := by
  have hp : (fun o => R.predicted t.val o) = fun o =>
      (c.trialOf β hT (some h)).predictedOutcomeAt _ _ _ out t.val o :=
    funext fun o => R.predicted_eq t.val ht out hout o
  rw [hp]
  unfold StackRecord.handedFor
  rw [hup]
  split_ifs with h0
  · rw [h0]
    exact c.softRunRecord_handedFirst β hT pol R.halt _ _ out ρ η hη t h0
  · have e : t.val - 1 + 1 = t.val := by omega
    have h1 := c.softRunRecord_handedDown β hT pol R.halt (fun t => L.ascend (R.passedTo t))
      (fun t o => L.ascend_nonneg _ (R.passedTo_nonneg t) o) out ρ η hη
      (⟨t.val - 1, by omega⟩ : Fin (H + 1)) (by show t.val - 1 < R.halt.stop; omega)
    refine h1.trans (congrArg some ?_)
    show (fun o => (c.trialOf β hT (some h)).predictedOutcomeAt _ _ _ out (t.val - 1 + 1) o) = _
    rw [e]

/-- **A record of a run of the stack that meets what is asked is valid**,
exactly: the upper trial's record, the link, each lower record, descent,
ascent, what the upper level received, and the carry between lower runs. -/
theorem StackRecords.valid {S : StackRecord rl nP nS nO nU H}
    (hS : c.StackRecords W pol L β hT η hη ρ f χ h R S)
    (hOk : c.StackOk W pol L β hT f χ h R) : S.Valid 0 := by
  have hS' := hS
  obtain ⟨out, hout, hup, hlink, hpass, hlow, hnone⟩ := hS'
  have hstop : S.upper.stop = ⟨R.halt.stop, Nat.lt_succ_of_le R.halt.stop_le⟩ := by
    rw [hup]; rfl
  have hle : ∀ t : Fin (H + 1), t ≤ S.upper.stop ↔ t.val ≤ R.halt.stop := fun t => by
    rw [hstop]; exact Iff.rfl
  refine
    { upper := ?_
      link_dist := fun o => ?_
      lower_iff := fun t => ?_
      passed_iff := fun t => ?_
      lower_valid := fun t Lr hl => ?_
      descend := fun t Lr d hl hd => ?_
      handed_some := fun t ht => ?_
      ascend := fun t Lr hl => ?_
      received := fun t x r₂ hx hr => ?_
      carried := fun t ht Lr Lr' hl hl' => ?_ }
  · rw [hup]
    exact c.softRunRecord_valid β hT pol R.halt _ _ out ρ η hη hout hOk.1
  · rw [hlink]
    exact ⟨L.nonneg o, by simp [L.sum_one o]⟩
  · rw [hle]
    constructor
    · intro hsome
      obtain ⟨Lr, hl⟩ := Option.isSome_iff_exists.mp hsome
      exact (hS.lower_records hl).1
    · intro ht
      obtain ⟨Lr, e, -⟩ := hlow t ht
      rw [e]; rfl
  · rw [hle, hpass]
    split_ifs with ht <;> simp [ht]
  · obtain ⟨ht, hrec⟩ := hS.lower_records hl
    exact W.valid _ Lr hrec (hOk.2 t.val ht)
  · obtain ⟨ht, hrec⟩ := hS.lower_records hl
    rw [StackRecords.handedFor hout hup t ht] at hd
    obtain rfl := Option.some.inj hd
    refine ⟨_, W.handed _ Lr hrec, fun s => ?_⟩
    rw [hlink]
    exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  · rw [StackRecords.handedFor hout hup t ((hle t).mp ht)]
    rfl
  · obtain ⟨ht, hrec⟩ := hS.lower_records hl
    rw [hpass, if_pos ht, W.passed _ Lr hrec, R.ascended t.val ht]
  · rw [hpass] at hx
    split_ifs at hx with ht
    obtain rfl := Option.some.inj hx
    rw [hup] at hr ⊢
    obtain ⟨-, rfl⟩ := c.eq_of_softRunRecord_step β hT pol R.halt _ _ out ρ η hη hr
    obtain ⟨β', act, handed, e⟩ := c.softRunStep_eq β hT pol R.halt out t
    have hto : R.passedTo t.val = R.passedState t.val := by
      funext s
      unfold StoppedDeepRunOver.passedTo
      rw [if_pos (Nat.lt_succ_of_le ht)]
    refine ⟨L.kernel (c.trialOf β hT (some h)).gen.model.A, L.ascend (R.passedTo t.val), ?_,
      fun s₂ s₁ => ?_, fun o => ?_⟩
    · show (if t.val ≤ R.halt.stop then some _ else none) = _
      rw [if_pos ht]
      rfl
    · rw [e, hlink]
      show |L.kernel (c.trialOf β hT (some h)).gen.model.A s₂ s₁ -
        ∑ o, (c.trialOf β hT (some h)).gen.model.A s₂ o * L.toState o s₁| ≤ 0
      unfold Link.kernel
      exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr
        (Finset.sum_congr rfl fun o _ => mul_comm _ _)))
    · rw [hlink, hto]
      exact le_of_eq (abs_eq_zero.mpr (sub_eq_zero.mpr rfl))
  · obtain ⟨h1, rec1⟩ := hS.lower_records hl
    obtain ⟨h2, rec2⟩ := hS.lower_records hl'
    exact W.carries _ _ Lr Lr' (R.carried t.val h1) rec1 rec2

/-- The record says the run was handed what the upper trial was handed. -/
theorem StackRecords.handed {S : StackRecord rl nP nS nO nU H}
    (hS : c.StackRecords W pol L β hT η hη ρ f χ h R S) :
    S.upper.dHanded = some h.first.p := by
  obtain ⟨out, hout, hup, -⟩ := hS
  rw [hup]; rfl

/-- **What the stack passes up is its upper record's end-of-run estimate of
step 0.** -/
theorem StackRecords.passed {S : StackRecord rl nP nS nO nU H}
    (hS : c.StackRecords W pol L β hT η hη ρ f χ h R S) :
    S.upper.smoothed 0 = some R.halt.estimate := by
  obtain ⟨out, hout, hup, -⟩ := hS
  rw [hup]
  show (if (0 : Fin (H + 1)).val ≤ R.halt.stop then some _ else none) = _
  simp only [Fin.val_zero, Nat.zero_le, if_true]
  rfl

/-- **The upper counts the stack carries are the upper record's counts
after**: learning reads nothing passed up after the stop. -/
theorem stack_learn_eq_after :
    (StoppingUpper.ofForgettingCounts (S₂ := Fin nS) (U₂ := Fin nU) (T₂ := H) L β hT η hη
        ρ).learn c h R.halt.stopTemperature R.halt.stop R.passedTo R.passedTo_nonneg =
      c.softRunAfter β hT (hd := some h) R.halt (fun t => L.ascend (R.passedTo t))
        (fun t o => L.ascend_nonneg _ (R.passedTo_nonneg t) o) ρ η hη :=
  Concentrations.learnSoftUpTo_congr_upTo (c.forget ρ) (c.trialOf β hT (some h)) η hη
    (L.kernel (c.trialOf β hT (some h)).gen.model.A)
    (L.kernel_nonneg _ (c.trialOf β hT (some h)).gen.model.A_nonneg)
    R.passedTo (fun τ => R.passedState τ) (fun t => L.ascend (R.passedTo t))
    (fun t => L.ascend (R.passedTo t)) (fun t o => L.ascend_nonneg _ (R.passedTo_nonneg t) o)
    (fun t o => L.ascend_nonneg _ (R.passedTo_nonneg t) o) R.halt.stopTemperature R.halt.stop
    (fun τ hτ => by
      funext s
      unfold StoppedDeepRunOver.passedTo
      rw [if_pos (Nat.lt_succ_of_le hτ)])
    (fun _ _ => rfl)

/-- **The record of a run of the stack carries to the record of a run that
starts from what the first left**: the upper tables and settings, the link,
and the last lower record to the next run's first. -/
theorem StackRecords.carries {c' : Concentrations (Fin nS) (Fin nO) (Fin nU) H}
    {h' : HandedDown (Fin nS)} {c₁' : lower.State}
    {R' : StoppedDeepRunOver lower (L.join (S₂ := Fin nS)) (c'.trialOf β hT (some h')) c₁'
      fun p => f p ≤ χ}
    {S S' : StackRecord rl nP nS nO nU H}
    (hc : c' = (StoppingUpper.ofForgettingCounts (S₂ := Fin nS) (U₂ := Fin nU) (T₂ := H) L β
      hT η hη ρ).learn c h R.halt.stopTemperature R.halt.stop R.passedTo R.passedTo_nonneg)
    (hc₁ : c₁' = R.lowerState (R.halt.stop + 1))
    (hS : c.StackRecords W pol L β hT η hη ρ f χ h R S)
    (hS' : c'.StackRecords W pol L β hT η hη ρ f χ h' R' S') : S.Carries S' := by
  have hafter := hc.trans stack_learn_eq_after
  subst hafter
  have hS₀ := hS
  have hS₀' := hS'
  obtain ⟨out, hout, hup, hlink, -⟩ := hS₀
  obtain ⟨out', hout', hup', hlink', -⟩ := hS₀'
  refine ⟨?_, by rw [hlink', hlink], fun Lr Lr' hl hl' => ?_⟩
  · rw [hup, hup']
    exact ⟨⟨_, _, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  · have hstop : S.upper.stop = ⟨R.halt.stop, Nat.lt_succ_of_le R.halt.stop_le⟩ := by
      rw [hup]; rfl
    rw [hstop] at hl
    obtain ⟨h1, rec1⟩ := hS.lower_records hl
    obtain ⟨h2, rec2⟩ := hS'.lower_records hl'
    exact W.carries _ _ Lr Lr'
      (R'.lowerState_zero.trans (hc₁.trans (R.carried R.halt.stop le_rfl))) rec1 rec2

/-- **With a link that has no zero column, what is asked of the upper trial
follows from a policy of positive habit**: the link's kernel on a likelihood
read from counts is positive, so no policy is ever ruled out. -/
theorem stackOk_of_link (hL : ∀ s₁, ∃ o, 0 < L.toState o s₁) (hE : ∃ π, 0 < c.e.weight π)
    (hlow : ∀ t (ht : t ≤ R.halt.stop), W.Ok (R.run t ht)) :
    c.StackOk W pol L β hT f χ h R := by
  refine ⟨fun t _ => ?_, hlow⟩
  obtain ⟨π, hπ⟩ := hE
  refine ⟨pol.symm π, by rw [Equiv.apply_symm_apply]; exact hπ, ?_⟩
  exact (c.trialOf β hT (some h)).softBeliefUnder_isSome_of_pos _ _ _
    (L.kernel_pos hL _ (c.trial_A_pos β hT)) _ t

end Concentrations

end Stack

section StackLevel

variable {nS₁ : ℕ} {lower : Level (Fin nS₁)} {rl : RecLevel nS₁} (W : LevelRecorded lower rl)
  {nP nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (pol : Fin nP ≃ Policy (Fin nU) H) (L : Link (Fin nO) (Fin nS₁))
  (β : PolicyTemperature) (hT : 0 < H) (η : ℝ) (hη : 0 ≤ η) (ρ : ForgetRates)
  (f : (Fin nS → ℝ) → ℝ) (χ : ℝ)

/-- **The step: a level stacked on a recorded level is recorded.** The upper
level is counts with the one-kind link that stop on a test `f estimate ≤ χ`
and forget between runs; its record is the `StackRecord` over the lower
level's records. -/
noncomputable def LevelRecorded.stack :
    LevelRecorded
      (lower.stackStopping
        (StoppingUpper.ofForgettingCounts (S₂ := Fin nS) (U₂ := Fin nU) (T₂ := H) L β hT η hη ρ)
        fun p => f p ≤ χ)
      (rl.stack nP nS nO nU H) where
  Ok := fun {c} {h} R => Concentrations.StackOk W pol L β hT f χ c.1 h R
  Records := fun {c} {h} R S => Concentrations.StackRecords W pol L β hT η hη ρ f χ c.1 h R S
  exists_records := fun R hOk => Concentrations.stackRecords_exists hOk
  valid := fun R S hS hOk => Concentrations.StackRecords.valid hS hOk
  handed := fun R S hS => Concentrations.StackRecords.handed hS
  passed := fun R S hS => Concentrations.StackRecords.passed hS
  prior_counts := fun R S hS s => by
    obtain ⟨out, hout, hup, -⟩ := hS
    show _ = S.upper.dBefore s / ∑ s', S.upper.dBefore s'
    rw [hup]
    rfl
  carries := fun R R' S S' hc hS hS' =>
    Concentrations.StackRecords.carries (congrArg Prod.fst hc) (congrArg Prod.snd hc) hS hS'

end StackLevel

/-! ## What is asked of the base level's runs is kept from run to run -/

section BaseKept

variable {nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (β : PolicyTemperature) (hT : 0 < H) (η : ℝ) (hη : 0 ≤ η) (ρ : ForgetRates)
  (f : (Fin nS → ℝ) → ℝ) (χ : ℝ)

/-- **A policy with positive habit keeps it at the next run**: forgetting
scales the habit by a positive rate and learning adds to it. -/
theorem Concentrations.next_habit_pos (c : Concentrations (Fin nS) (Fin nO) (Fin nU) H)
    (h : HandedDown (Fin nS))
    (r : StoppedRun (c.trialOf β hT (some h)) fun p => f p ≤ χ) (π : Policy (Fin nU) H)
    (hπ : 0 < c.e.weight π) : 0 < ((c.forget ρ).learnFromStopped η hη r).e.weight π := by
  show 0 < ρ.e.val * c.e.weight π + η * _
  exact add_pos_of_pos_of_nonneg (mul_pos ρ.e.pos hπ)
    (mul_nonneg hη (Trial.softPosteriorAt_nonneg _ _ _ _ _ _ _))

variable {nS₂ nO₂ : ℕ} {x₂ : Trial (Fin nS₂) (Fin nO₂) (Fin nU) H}
  {J : Join (Fin nO₂) (Fin nS) (Fin nS₂) (Fin nS)}
  {c₁ : Concentrations (Fin nS) (Fin nO) (Fin nU) H} {test : (Fin nS₂ → ℝ) → Prop}

/-- **Over the base level, every lower run of a stack meets what is asked if
the lower counts the stack started from give some policy positive habit.** -/
theorem StoppedDeepRunOver.base_habit_pos
    (R : StoppedDeepRunOver
      (Level.ofForgettingTrial (S := Fin nS) (O := Fin nO) (U := Fin nU) (T := H)
        β hT η hη ρ fun p => f p ≤ χ) J x₂ c₁ test)
    (π : Policy (Fin nU) H) (hπ : 0 < c₁.e.weight π) :
    ∀ t, t ≤ R.halt.stop → 0 < (Concentrations.e (R.lowerState t)).weight π
  | 0, _ => by rw [R.lowerState_zero]; exact hπ
  | t + 1, ht => by
    have ht' : t ≤ R.halt.stop := Nat.le_of_succ_le ht
    rw [R.carried t ht']
    exact Concentrations.next_habit_pos β hT η hη ρ f χ _ _ (R.run t ht') π
      (StoppedDeepRunOver.base_habit_pos R π hπ t ht')

end BaseKept

/-! ## What is asked follows from the starting counts -/

section KeptBase

variable {nP nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (pol : Fin nP ≃ Policy (Fin nU) H) (β : PolicyTemperature) (hT : 0 < H) (η : ℝ)
  (hη : 0 ≤ η) (ρ : ForgetRates) (f : (Fin nS → ℝ) → ℝ) (χ : ℝ)

/-- **At the base, what is asked is that the counts give some policy positive
habit, and it is kept.** -/
noncomputable def LevelRecorded.ofForgettingTrial_kept :
    (LevelRecorded.ofForgettingTrial (nO := nO) pol β hT η hη ρ f χ).Kept where
  Good := fun c => ∃ π, 0 < (Concentrations.e c).weight π
  ok_of_good := fun _ hG => hG
  good_next := fun {c} {h} r hG => by
    obtain ⟨π, hπ⟩ := hG
    exact ⟨π, Concentrations.next_habit_pos β hT η hη ρ f χ c h r π hπ⟩

end KeptBase

section KeptStack

variable {nS₁ : ℕ} {lower : Level (Fin nS₁)} {rl : RecLevel nS₁} {W : LevelRecorded lower rl}
  {nP nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (pol : Fin nP ≃ Policy (Fin nU) H) (L : Link (Fin nO) (Fin nS₁))
  (β : PolicyTemperature) (hT : 0 < H) (η : ℝ) (hη : 0 ≤ η) (ρ : ForgetRates)
  (f : (Fin nS → ℝ) → ℝ) (χ : ℝ)

/-- The lower level's condition holds of the state every lower run of a
stack starts from, and of the state the last one leaves. -/
theorem StoppedDeepRunOver.lowerState_good (G : W.Kept)
    {x₂ : Trial (Fin nS) (Fin nO) (Fin nU) H} {c₁ : lower.State} {test : (Fin nS → ℝ) → Prop}
    (R : StoppedDeepRunOver lower (L.join (S₂ := Fin nS)) x₂ c₁ test) (hG : G.Good c₁) :
    ∀ t, t ≤ R.halt.stop + 1 → G.Good (R.lowerState t)
  | 0, _ => by rw [R.lowerState_zero]; exact hG
  | t + 1, ht => by
    have ht' : t ≤ R.halt.stop := Nat.le_of_succ_le_succ ht
    rw [R.carried t ht']
    exact G.good_next _ (StoppedDeepRunOver.lowerState_good G R hG t (Nat.le_succ_of_le ht'))

/-- **Over a link with no zero column, what is asked of a stack follows from
its starting counts and is kept**: some policy has positive habit in the
upper counts, and the lower level's condition holds of the lower state. -/
noncomputable def LevelRecorded.Kept.stack (G : W.Kept) (hL : ∀ s₁, ∃ o, 0 < L.toState o s₁) :
    (W.stack pol L β hT η hη ρ f χ).Kept where
  Good := fun c => (∃ π, 0 < (Concentrations.e c.1).weight π) ∧ G.Good c.2
  ok_of_good := fun {c} {h} R hG =>
    Concentrations.stackOk_of_link hL hG.1 fun t ht =>
      G.ok_of_good _ (StoppedDeepRunOver.lowerState_good L G R hG.2 t (Nat.le_succ_of_le ht))
  good_next := fun {c} {h} R hG => by
    refine ⟨?_, StoppedDeepRunOver.lowerState_good L G R hG.2 _ le_rfl⟩
    obtain ⟨π, hπ⟩ := hG.1
    refine ⟨π, ?_⟩
    show 0 < ρ.e.val * (Concentrations.e c.1).weight π + η * _
    exact add_pos_of_pos_of_nonneg (mul_pos ρ.e.pos hπ)
      (mul_nonneg hη (Trial.softPosteriorAt_nonneg _ _ _ _ _ _ _))

end KeptStack

/-! ## Any depth, and three levels -/

/-- The record of a tower of `n + 1` levels of the same sizes. -/
def RecLevel.tower (nP nS nO nU H : ℕ) : ℕ → RecLevel nS
  | 0 => RecLevel.ofTrial nP nS nO nU H
  | n + 1 => (RecLevel.tower nP nS nO nU H n).stack nP nS nO nU H

section Tower

variable {nP nS nO nU H : ℕ} [NeZero nS] [NeZero nO]
  (pol : Fin nP ≃ Policy (Fin nU) H) (L : Link (Fin nO) (Fin nS))
  (β : PolicyTemperature) (hT : 0 < H) (η : ℝ) (hη : 0 ≤ η) (ρ : ForgetRates)
  (f : (Fin nS → ℝ) → ℝ) (χ : ℝ)

/-- **A tower of any depth is recorded**: the base, and the step applied
once per level above it. -/
noncomputable def LevelRecorded.tower : ∀ n : ℕ,
    LevelRecorded
      (Level.towerForgetting (U := Fin nU) (T := H) L β hT η hη ρ (fun p => f p ≤ χ) n)
      (RecLevel.tower nP nS nO nU H n)
  | 0 => LevelRecorded.ofForgettingTrial pol β hT η hη ρ f χ
  | n + 1 => (LevelRecorded.tower n).stack pol L β hT η hη ρ f χ

/-- **Every run of a tower of any depth that meets what is asked of it has a
valid record.** -/
theorem Level.towerForgetting_exists_valid (n : ℕ)
    {c : (Level.towerForgetting (U := Fin nU) (T := H) L β hT η hη ρ (fun p => f p ≤ χ)
      n).State}
    {h : HandedDown (Fin nS)}
    (r : (Level.towerForgetting (U := Fin nU) (T := H) L β hT η hη ρ (fun p => f p ≤ χ)
      n).Run c h)
    (hOk : (LevelRecorded.tower pol L β hT η hη ρ f χ n).Ok r) :
    ∃ R, (LevelRecorded.tower pol L β hT η hη ρ f χ n).Records r R ∧
      (RecLevel.tower nP nS nO nU H n).Valid R 0 :=
  (LevelRecorded.tower pol L β hT η hη ρ f χ n).exists_valid r hOk

end Tower

section Three

variable {nP₁ nS₁ nO₁ nU₁ H₁ nP₂ nS₂ nO₂ nU₂ H₂ nP₃ nS₃ nO₃ nU₃ H₃ : ℕ}
  [NeZero nS₁] [NeZero nO₁] [NeZero nS₂] [NeZero nO₂] [NeZero nS₃] [NeZero nO₃]
  (pol₁ : Fin nP₁ ≃ Policy (Fin nU₁) H₁) (pol₂ : Fin nP₂ ≃ Policy (Fin nU₂) H₂)
  (pol₃ : Fin nP₃ ≃ Policy (Fin nU₃) H₃)
  (L₂ : Link (Fin nO₂) (Fin nS₁)) (L₃ : Link (Fin nO₃) (Fin nS₂))
  (β₁ β₂ β₃ : PolicyTemperature) (hT₁ : 0 < H₁) (hT₂ : 0 < H₂) (hT₃ : 0 < H₃)
  (η₁ η₂ η₃ : ℝ) (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂) (hη₃ : 0 ≤ η₃) (ρ₁ ρ₂ ρ₃ : ForgetRates)
  (f₁ : (Fin nS₁ → ℝ) → ℝ) (f₂ : (Fin nS₂ → ℝ) → ℝ) (f₃ : (Fin nS₃ → ℝ) → ℝ) (χ₁ χ₂ χ₃ : ℝ)

/-- Three levels, each with its own sizes, rates, link and test. -/
noncomputable def Level.threeForgetting : Level (Fin nS₃) :=
  ((Level.ofForgettingTrial (S := Fin nS₁) (O := Fin nO₁) (U := Fin nU₁) (T := H₁)
      β₁ hT₁ η₁ hη₁ ρ₁ fun p => f₁ p ≤ χ₁).stackStopping
    (StoppingUpper.ofForgettingCounts (S₂ := Fin nS₂) (U₂ := Fin nU₂) (T₂ := H₂) L₂ β₂ hT₂ η₂
      hη₂ ρ₂) fun p => f₂ p ≤ χ₂).stackStopping
    (StoppingUpper.ofForgettingCounts (S₂ := Fin nS₃) (U₂ := Fin nU₃) (T₂ := H₃) L₃ β₃ hT₃ η₃
      hη₃ ρ₃) fun p => f₃ p ≤ χ₃

/-- **Three levels are recorded**: the step applied twice to the base. -/
noncomputable def LevelRecorded.three :
    LevelRecorded
      (Level.threeForgetting (nO₁ := nO₁) (nU₁ := nU₁) (nU₂ := nU₂) (nU₃ := nU₃) L₂ L₃ β₁ β₂ β₃ hT₁ hT₂ hT₃
        η₁ η₂ η₃ hη₁ hη₂ hη₃ ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃)
      (((RecLevel.ofTrial nP₁ nS₁ nO₁ nU₁ H₁).stack nP₂ nS₂ nO₂ nU₂ H₂).stack
        nP₃ nS₃ nO₃ nU₃ H₃) :=
  ((LevelRecorded.ofForgettingTrial pol₁ β₁ hT₁ η₁ hη₁ ρ₁ f₁ χ₁).stack pol₂ L₂ β₂ hT₂ η₂ hη₂ ρ₂
    f₂ χ₂).stack pol₃ L₃ β₃ hT₃ η₃ hη₃ ρ₃ f₃ χ₃

/-- **Every run of three levels that meets what is asked of it has a valid
three-level record.** -/
theorem Level.threeForgetting_exists_valid
    {c : (Level.threeForgetting (nO₁ := nO₁) (nU₁ := nU₁) (nU₂ := nU₂) (nU₃ := nU₃) L₂ L₃ β₁ β₂ β₃ hT₁ hT₂
      hT₃ η₁ η₂ η₃ hη₁ hη₂ hη₃ ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃).State}
    {h : HandedDown (Fin nS₃)}
    (r : (Level.threeForgetting (nO₁ := nO₁) (nU₁ := nU₁) (nU₂ := nU₂) (nU₃ := nU₃) L₂ L₃ β₁ β₂ β₃ hT₁ hT₂
      hT₃ η₁ η₂ η₃ hη₁ hη₂ hη₃ ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃).Run c h)
    (hOk : (LevelRecorded.three pol₁ pol₂ pol₃ L₂ L₃ β₁ β₂ β₃ hT₁ hT₂ hT₃ η₁ η₂ η₃ hη₁ hη₂ hη₃
      ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃).Ok r) :
    ∃ R : ThreeLevelRecord nP₃ nS₃ nO₃ nU₃ H₃ nP₂ nS₂ nO₂ nU₂ H₂ nP₁ nS₁ nO₁ nU₁ H₁,
      (LevelRecorded.three pol₁ pol₂ pol₃ L₂ L₃ β₁ β₂ β₃ hT₁ hT₂ hT₃ η₁ η₂ η₃ hη₁ hη₂ hη₃
        ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃).Records r R ∧ R.Valid 0 :=
  (LevelRecorded.three pol₁ pol₂ pol₃ L₂ L₃ β₁ β₂ β₃ hT₁ hT₂ hT₃ η₁ η₂ η₃ hη₁ hη₂ hη₃
    ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃).exists_valid r hOk

/-- Over links with no zero column, what is asked of three levels follows
from the three starting count sets. -/
noncomputable def LevelRecorded.three_kept (hL₂ : ∀ s₁, ∃ o, 0 < L₂.toState o s₁)
    (hL₃ : ∀ s₂, ∃ o, 0 < L₃.toState o s₂) :
    (LevelRecorded.three (nO₁ := nO₁) pol₁ pol₂ pol₃ L₂ L₃ β₁ β₂ β₃ hT₁ hT₂ hT₃ η₁ η₂ η₃ hη₁ hη₂ hη₃
      ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃).Kept :=
  (((LevelRecorded.ofForgettingTrial_kept pol₁ β₁ hT₁ η₁ hη₁ ρ₁ f₁ χ₁).stack pol₂ L₂ β₂ hT₂ η₂
    hη₂ ρ₂ f₂ χ₂ hL₂).stack pol₃ L₃ β₃ hT₃ η₃ hη₃ ρ₃ f₃ χ₃ hL₃)

/-- **Three levels, from their starting counts.** If neither link has a zero
column and each level's counts give some policy positive habit, every run of
the three levels started from the top level's own prior has a three-level
record that is valid as the top of a tower: valid, exactly, with the top
level's first-state belief its own counts'. -/
theorem Level.threeForgetting_exists_topValid
    (hL₂ : ∀ s₁, ∃ o, 0 < L₂.toState o s₁) (hL₃ : ∀ s₂, ∃ o, 0 < L₃.toState o s₂)
    (c₃ : Concentrations (Fin nS₃) (Fin nO₃) (Fin nU₃) H₃)
    (c₂ : Concentrations (Fin nS₂) (Fin nO₂) (Fin nU₂) H₂)
    (c₁ : Concentrations (Fin nS₁) (Fin nO₁) (Fin nU₁) H₁)
    (hE₃ : ∃ π, 0 < c₃.e.weight π) (hE₂ : ∃ π, 0 < c₂.e.weight π)
    (hE₁ : ∃ π, 0 < c₁.e.weight π)
    (r : (Level.threeForgetting (nO₁ := nO₁) (nU₁ := nU₁) (nU₂ := nU₂) (nU₃ := nU₃) L₂ L₃ β₁ β₂
      β₃ hT₁ hT₂ hT₃ η₁ η₂ η₃ hη₁ hη₂ hη₃ ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃).Run (c₃, (c₂, c₁))
      ⟨(Level.threeForgetting (nO₁ := nO₁) (nU₁ := nU₁) (nU₂ := nU₂) (nU₃ := nU₃) L₂ L₃ β₁ β₂
        β₃ hT₁ hT₂ hT₃ η₁ η₂ η₃ hη₁ hη₂ hη₃ ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃).prior
        (c₃, (c₂, c₁))⟩) :
    ∃ R : ThreeLevelRecord nP₃ nS₃ nO₃ nU₃ H₃ nP₂ nS₂ nO₂ nU₂ H₂ nP₁ nS₁ nO₁ nU₁ H₁,
      (LevelRecorded.three pol₁ pol₂ pol₃ L₂ L₃ β₁ β₂ β₃ hT₁ hT₂ hT₃ η₁ η₂ η₃ hη₁ hη₂ hη₃
        ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃).Records r R ∧
      (((RecLevel.ofTrial nP₁ nS₁ nO₁ nU₁ H₁).stack nP₂ nS₂ nO₂ nU₂ H₂).stack
        nP₃ nS₃ nO₃ nU₃ H₃).TopValid R 0 :=
  (LevelRecorded.three pol₁ pol₂ pol₃ L₂ L₃ β₁ β₂ β₃ hT₁ hT₂ hT₃ η₁ η₂ η₃ hη₁ hη₂ hη₃
    ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃).exists_topValid r
    ((LevelRecorded.three_kept pol₁ pol₂ pol₃ L₂ L₃ β₁ β₂ β₃ hT₁ hT₂ hT₃ η₁ η₂ η₃ hη₁ hη₂ hη₃
      ρ₁ ρ₂ ρ₃ f₁ f₂ f₃ χ₁ χ₂ χ₃ hL₂ hL₃).ok_of_good r ⟨hE₃, hE₂, hE₁⟩)

end Three

end DarkTower.AIF

#print axioms DarkTower.AIF.Level.threeForgetting_exists_valid
#print axioms DarkTower.AIF.Level.threeForgetting_exists_topValid
#print axioms DarkTower.AIF.Level.towerForgetting_exists_valid
