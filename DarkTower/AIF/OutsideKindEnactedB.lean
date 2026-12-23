import DarkTower.AIF.OutsideKindOptional
import DarkTower.AIF.TaskModelContract
import DarkTower.AIF.LevelRecordOfRun

/-!
# Enacted B for the optional outside upper level

A sibling continuation for horizon one. It calls the optional-outside A/C
learner on the same stopped run and learns B from the enacted-action statistic.
The upper initial model and habit are given, not learned. This module adds no
upper record schema or producer.
-/

namespace DarkTower.AIF.OutsideKindEnactedB

open scoped BigOperators
open PolicyPrecision PolicyRollout PolicyHorizon

/-- Positive raw counts, in learner order `u source successor`. -/
structure RawB (S U : Type) where
  b : U → S → S → ℝ
  pos : ∀ u s s', 0 < b u s s'

namespace RawB

variable {S U : Type} {O : Type*} [Fintype S]

noncomputable def norm (B : RawB S U) (u : U) (s s' : S) : ℝ := B.b u s s' / ∑ z, B.b u s z

theorem row_pos (B : RawB S U) (u : U) (s : S) : 0 < ∑ z, B.b u s z :=
  Finset.sum_pos (fun z _ => B.pos u s z) ⟨s, Finset.mem_univ _⟩

/-- Change only the transition model of the given forward model. -/
noncomputable def install [DecidableEq S] [Fintype O] [DecidableEq O]
    (B : RawB S U) (F : ForwardModel S O U) : ForwardModel S O U :=
  { F with
    B := B.norm
    B_nonneg := fun u s s' => (div_pos (B.pos u s s') (B.row_pos u s)).le
    B_rowsum := fun u s => by
      simp only [norm, ← Finset.sum_div, div_self (B.row_pos u s).ne'] }

/-- `stat` is in payload order `u successor source`. The transpose is here,
where payload terms are added to the raw learner counts. -/
noncomputable def update (B : RawB S U) (ω : ForgetRate) (η : ℝ) (hη : 0 ≤ η)
    (stat : U → S → S → ℝ) (hstat : ∀ u s' s, 0 ≤ stat u s' s) : RawB S U where
  b := fun u s s' => ω.val * B.b u s s' + η * stat u s' s
  pos := fun u s s' => add_pos_of_pos_of_nonneg (mul_pos ω.pos (B.pos u s s'))
    (mul_nonneg hη (hstat u s' s))

/-- A seam compares raw rows, not just their normalized probabilities. -/
def CarriesB (after before : RawB S U) : Prop := before.b = after.b

end RawB

/-- The H=1 enacted-action statistic: smooth under the unique policy that
uses this action. This is the product of smoothed marginals, not an observed
transition or a joint two-state smoother. `none` is stop 0. -/
noncomputable def enactedPairMass {S O U Ω : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [DecidableEq U] [Fintype Ω]
    (x : Trial S O U 1) (K : S → Ω → ℝ) (ξ : ℕ → Ω → ℝ)
    (enacted : Option U) (u : U) (s' s : S) : ℝ :=
  match enacted with
  | none => 0
  | some a => if u = a then
      x.softSmoothedMassUpTo K ξ 1 (fun _ => a) 1 s' *
        x.softSmoothedMassUpTo K ξ 1 (fun _ => a) 0 s
    else 0

theorem enactedPairMass_nonneg {S O U Ω : Type*} [Fintype S] [DecidableEq S] [Fintype U]
    [Fintype O] [DecidableEq O] [DecidableEq U] [Fintype Ω]
    (x : Trial S O U 1) (K : S → Ω → ℝ) (hK : ∀ s o, 0 ≤ K s o) (ξ : ℕ → Ω → ℝ)
    (enacted : Option U) (u : U) (s' s : S) : 0 ≤ enactedPairMass x K ξ enacted u s' s := by
  cases enacted with
  | none => exact le_rfl
  | some a =>
    change 0 ≤ if u = a then _ else 0
    split_ifs
    · exact mul_nonneg (x.softSmoothedMassUpTo_nonneg K hK ξ 1 _ 1 s')
        (x.softSmoothedMassUpTo_nonneg K hK ξ 1 _ 0 s)
    · exact le_rfl

theorem enactedPairMass_off {S O U Ω : Type*} [Fintype S] [DecidableEq S]
    [Fintype O] [DecidableEq O] [DecidableEq U] [Fintype Ω]
    (x : Trial S O U 1) (K : S → Ω → ℝ) (ξ : ℕ → Ω → ℝ)
    (enacted : Option U) (u : U) (s' s : S) (hu : some u ≠ enacted) :
    enactedPairMass x K ξ enacted u s' s = 0 := by
  cases enacted with
  | none => rfl
  | some a => exact if_neg (fun h => hu (congrArg some h))

section Upper

variable {nS₁ : ℕ} {O₂ Oe S₂ U₂ : Type} [Fintype O₂] [Fintype Oe]
  [DecidableEq O₂] [DecidableEq Oe] [Nonempty O₂] [Nonempty Oe] [Fintype S₂] [DecidableEq S₂]
  [Fintype U₂] [DecidableEq U₂] {O₀ : Type*} [Fintype O₀] [DecidableEq O₀]
  {lower : Level (Fin nS₁)}

structure Setup (lower : Level (Fin nS₁)) (O₂ Oe S₂ U₂ : Type) (O₀ : Type*)
    [Fintype Oe] [Fintype S₂] [DecidableEq S₂] [Fintype O₀] [DecidableEq O₀] where
  link : Link O₂ (Fin nS₁)
  outsidePrior : Belief Oe
  fixed : ForwardModel S₂ O₀ U₂
  habit : Habit (Policy U₂ 1)
  β : PolicyTemperature
  ηAC : ℝ
  hηAC : 0 ≤ ηAC
  ρAC : KindForgetRates Bool
  ηB : ℝ
  hηB : 0 ≤ ηB
  ωB : ForgetRate
  test : (S₂ → ℝ) → Prop
  lowerRecords : RecLevel nS₁
  recording : LevelRecorded lower lowerRecords
  /-- How a lower record establishes enactment of an upper action. This is
  used only with a proof that the record belongs to the actual lower run. -/
  ground : ∀ {c : lower.State} {h : HandedDown (Fin nS₁)},
    lower.Run c h → lowerRecords.Rec → U₂ → Prop

abbrev UpperTables (S₂ U₂ O₂ Oe : Type) := KindCounts S₂ (Two O₂ Oe) × RawB S₂ U₂
abbrev State (lower : Level (Fin nS₁)) (S₂ U₂ O₂ Oe : Type) := UpperTables S₂ U₂ O₂ Oe × lower.State

variable (K : Setup lower O₂ Oe S₂ U₂ O₀)

noncomputable abbrev Setup.upper (c : UpperTables S₂ U₂ O₂ Oe) :
    StoppingUpper S₂ (∀ m, Two O₂ Oe m) U₂ (Fin nS₁ × Option Oe) (Σ m, Two O₂ Oe m) 1 :=
  StoppingUpper.ofKindCountsOutsideOptional K.link (c.2.install K.fixed) K.habit K.β
    Nat.one_pos K.ηAC K.hηAC K.ρAC

noncomputable abbrev Setup.wrapped := lower.withOutsideOptional K.outsidePrior

noncomputable abbrev Setup.trial (c : UpperTables S₂ U₂ O₂ Oe) := (K.upper c).trial c.1

abbrev StockRun (c : State lower S₂ U₂ O₂ Oe) (h : HandedDown S₂) :=
  StoppedDeepRunOver K.wrapped (outsideJoinOptional K.link) ((K.upper c.1).trialFrom c.1.1 h) c.2 K.test

variable {K} {c : State lower S₂ U₂ O₂ Oe} {h : HandedDown S₂}

def action (R : StockRun K c h) : Option U₂ :=
  if ht : 0 < R.halt.stop then some (R.halt.turn 0 ht).action else none

local notation "X" => StoppingUpper.trialFrom (Setup.upper K (Prod.fst c)) (Prod.fst (Prod.fst c)) h
local notation "J" => outsideJoinOptional (S₂ := S₂) K.link

noncomputable def expectedStat (R : StockRun K c h) : U₂ → S₂ → S₂ → ℝ :=
  enactedPairMass X ((J).kernel (X).gen.model.A) (fun t => (J).up (R.passedTo t)) (action R)

/-- The statistic and the record supporting enactment are indexed by the same
actual optional-outside stopped run that the continuation consumes. -/
structure Run (K : Setup lower O₂ Oe S₂ U₂ O₀) (c : State lower S₂ U₂ O₂ Oe) (h : HandedDown S₂) where
  stock : StockRun K c h
  stepOneRecord : ∀ ht : 0 < stock.halt.stop,
    {q : K.lowerRecords.Rec // K.recording.Records (stock.run 1 ht).1 q ∧
      K.ground (stock.run 1 ht).1 q (stock.halt.turn 0 ht).action}
  stat : U₂ → S₂ → S₂ → ℝ
  stat_eq : stat = expectedStat stock

/-- The witness for the actual turn is extracted from its actual lower record;
there is no separately supplied action or run-only witness. -/
theorem Run.enacted (R : Run K c h) (ht : 0 < R.stock.halt.stop) :
    ∃ q, K.recording.Records (R.stock.run 1 ht).1 q ∧
      K.ground (R.stock.run 1 ht).1 q (R.stock.halt.turn 0 ht).action :=
  ⟨(R.stepOneRecord ht).val, (R.stepOneRecord ht).property⟩

theorem stat_nonneg (R : Run K c h) (u : U₂) (s' s : S₂) : 0 ≤ R.stat u s' s := by
  rw [R.stat_eq]
  exact enactedPairMass_nonneg X _ ((J).kernel_nonneg _ (X).gen.model.A_nonneg) _ _ u s' s

noncomputable def afterB (R : Run K c h) : RawB S₂ U₂ :=
  c.1.2.update K.ωB K.ηB K.hηB R.stat (stat_nonneg R)

noncomputable def afterAC (R : Run K c h) : KindCounts S₂ (Two O₂ Oe) :=
  (K.upper c.1).learn c.1.1 h R.stock.halt.stopTemperature R.stock.halt.stop
    R.stock.passedTo R.stock.passedTo_nonneg

/-- The stock callback still learns A/C only; the sibling level's `next`
sees the full run and updates its carried raw B and actual lower state. -/
noncomputable def Setup.level (K : Setup lower O₂ Oe S₂ U₂ O₀) : Level S₂ where
  State := State lower S₂ U₂ O₂ Oe
  prior := fun c => initialBeliefAsBelief (K.trial c.1).gen.model
  Run := Run K
  estimate := fun R => R.stock.halt.estimate
  estimate_nonneg := fun R => R.stock.halt.estimate_nonneg
  steps := fun R => R.stock.halt.stop + 1
  totalSteps := fun R => ∑ t : Fin (R.stock.halt.stop + 1),
    lower.totalSteps (R.stock.run t.val (Nat.le_of_lt_succ t.isLt)).1
  next := fun R => ((afterAC R, afterB R), R.stock.lowerState (R.stock.halt.stop + 1))

theorem next_b (R : Run K c h) (u s s') :
    (K.level.next R).1.2.b u s s' = K.ωB.val * c.1.2.b u s s' + K.ηB * R.stat u s' s := rfl

/-- At a positive stop the action in the update is grounded by the original
lower run at step 1, not just by the selected label in the upper turn. -/
theorem next_b_enacted (R : Run K c h) (ht : 0 < R.stock.halt.stop) (s s' : S₂) :
    let u := (R.stock.halt.turn 0 ht).action
    (∃ q, K.recording.Records (R.stock.run 1 ht).1 q ∧ K.ground (R.stock.run 1 ht).1 q u) ∧
      action R.stock = some u ∧
      (K.level.next R).1.2.b u s s' = K.ωB.val * c.1.2.b u s s' + K.ηB * R.stat u s' s :=
  ⟨R.enacted ht, dif_pos ht, next_b R _ s s'⟩

theorem next_b_off (R : Run K c h) (u s s') (hu : some u ≠ action R.stock) :
    (K.level.next R).1.2.b u s s' = K.ωB.val * c.1.2.b u s s' := by
  rw [next_b, R.stat_eq]
  rw [show expectedStat R.stock u s' s = 0 from enactedPairMass_off X _ _ _ u s' s hu]
  rw [mul_zero, add_zero]

theorem next_b_stop_zero (R : Run K c h) (ht : R.stock.halt.stop = 0) (u s s') :
    (K.level.next R).1.2.b u s s' = K.ωB.val * c.1.2.b u s s' :=
  next_b_off R u s s' (by simp [action, ht])

theorem next_a (R : Run K c h) (m : Bool) (s : S₂) (o : Two O₂ Oe m) :
    (K.level.next R).1.1.a m s o = (K.ρAC.a m).val * c.1.1.a m s o +
      K.ηAC * ∑ t ∈ Finset.range (R.stock.halt.stop + 1),
        outsideUpOptional K.link (R.stock.passedTo t) m o *
          outsideOptionalEstimate K.link X R.stock.halt.stopTemperature R.stock.halt.stop
            R.stock.passedTo t s :=
  StoppingUpper.ofKindCountsOutsideOptional_learn_a K.link (c.1.2.install K.fixed) K.habit K.β
    Nat.one_pos K.ηAC K.hηAC K.ρAC c.1.1 h R.stock.halt.stopTemperature R.stock.halt.stop
    R.stock.passedTo R.stock.passedTo_nonneg m s o

theorem next_c (R : Run K c h) (m : Bool) (o : Two O₂ Oe m) :
    (K.level.next R).1.1.c m o = (K.ρAC.c m).val * c.1.1.c m o +
      K.ηAC * ∑ t ∈ Finset.range (R.stock.halt.stop + 1),
        outsideUpOptional K.link (R.stock.passedTo t) m o :=
  StoppingUpper.ofKindCountsOutsideOptional_learn_c K.link (c.1.2.install K.fixed) K.habit K.β
    Nat.one_pos K.ηAC K.hηAC K.ρAC c.1.1 h R.stock.halt.stopTemperature R.stock.halt.stop
    R.stock.passedTo R.stock.passedTo_nonneg m o

omit [DecidableEq U₂] in
theorem trial_reads_b (a : UpperTables S₂ U₂ O₂ Oe) : (K.trial a).gen.model.B = a.2.norm := rfl

omit [DecidableEq U₂] in
theorem trial_fixed_de (a : UpperTables S₂ U₂ O₂ Oe) :
    (K.trial a).gen.model.q₀ = K.fixed.q₀ ∧ (K.trial a).gen.E = K.habit := ⟨rfl, rfl⟩

theorem next_fixed_de (R : Run K c h) :
    (K.trial (K.level.next R).1).gen.model.q₀ = (K.trial c.1).gen.model.q₀ ∧
    (K.trial (K.level.next R).1).gen.E = (K.trial c.1).gen.E := ⟨rfl, rfl⟩

omit [DecidableEq U₂] in
theorem trial_from_handed_and_fixed_habit :
    (X).gen.model.q₀ = h.first.p ∧ (X).gen.E = K.habit := ⟨rfl, rfl⟩

theorem next_raw_carry (R : Run K c h) {c' : State lower S₂ U₂ O₂ Oe}
    (hc : c' = K.level.next R) : RawB.CarriesB (afterB R) c'.1.2 := by
  subst c'
  rfl

theorem next_trial_reads_after (R : Run K c h) {c' : State lower S₂ U₂ O₂ Oe}
    (hc : c' = K.level.next R) (h' : HandedDown S₂) (u s s') :
    ((K.upper c'.1).trialFrom c'.1.1 h').gen.model.B u s s' =
      (afterB R).b u s s' / ∑ z, (afterB R).b u s z := by
  subst c'
  rfl

theorem next_lower (R : Run K c h) :
    (K.level.next R).2 = R.stock.lowerState (R.stock.halt.stop + 1) := rfl

/-- Number the already-computed B update without changing the underlying
run or defining an upper record. -/
noncomputable def payload {nS nU : ℕ} (states : Fin nS ≃ S₂) (actions : Fin nU ≃ U₂)
    (R : Run K c h) : LearnedTransitions nS nU where
  before := fun u s' s => c.1.2.b (actions u) (states s) (states s')
  after := fun u s' s => (afterB R).b (actions u) (states s) (states s')
  omega := K.ωB.val
  eta := K.ηB
  pairMass := fun u s' s => R.stat (actions u) (states s') (states s)

def PayloadValidFor {nS nU : ℕ} (states : Fin nS ≃ S₂) (actions : Fin nU ≃ U₂)
    (R : Run K c h) (B : LearnedTransitions nS nU) : Prop :=
  B.Valid ∧ B.pairMass = (payload states actions R).pairMass ∧
    B.before = (payload states actions R).before ∧ B.after = (payload states actions R).after ∧
    B.omega = K.ωB.val ∧ B.eta = K.ηB

theorem payload_valid {nS nU : ℕ} (states : Fin nS ≃ S₂) (actions : Fin nU ≃ U₂)
    (R : Run K c h) : PayloadValidFor states actions R (payload states actions R) :=
  ⟨⟨K.ωB.pos, K.ωB.le_one, K.hηB, fun u s' s => c.1.2.pos (actions u) (states s) (states s'),
    fun _ _ _ => rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem payload_carries {nS nU : ℕ} (states : Fin nS ≃ S₂) (actions : Fin nU ≃ U₂)
    (R : Run K c h) {c' : State lower S₂ U₂ O₂ Oe} {h' : HandedDown S₂} (R' : Run K c' h')
    (hc : c' = K.level.next R) {B B' : LearnedTransitions nS nU}
    (hB : PayloadValidFor states actions R B) (hB' : PayloadValidFor states actions R' B') :
    B'.before = B.after := by
  subst c'
  rw [hB'.2.2.1, hB.2.2.2.1]
  rfl


end Upper

/-! A prepared two-state, two-action run. Both observation kinds are
singletons, so the state posterior after the one step comes from the actual
transition. This is a calculation on a run of the sibling continuation,
not a live data source. -/
namespace Examples

private instance : ∀ m, Unique (Two Unit Unit m)
  | false => inferInstanceAs (Unique Unit)
  | true => inferInstanceAs (Unique Unit)

private abbrev lower : Level (Fin 1) where
  State := ℕ
  prior := fun _ => ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  Run := fun _ _ => Bool
  estimate := fun _ _ => 1
  estimate_nonneg := fun _ _ => zero_le_one
  steps := fun _ => 1
  totalSteps := fun _ => 1
  next := fun {n} _ => n + 1

/-- Include the input position and handed belief so this is a record of the
particular lower run, not just a second action label. -/
private structure LowerRecord where
  position : ℕ
  first : Fin 1 → ℝ
  enacted : Bool

private def lowerRecords : RecLevel 1 where
  Rec := LowerRecord
  Valid := fun q _ => q.first 0 = 1
  handed := fun q => some q.first
  passed := fun _ => some (fun _ => 1)
  dCounts := fun _ _ => 1
  Carries := fun q q' => q'.position = q.position + 1

private def lowerRecording : LevelRecorded lower lowerRecords where
  Ok := fun _ => True
  Records := fun {n} {h} r q => q = LowerRecord.mk n h.first.p r
  exists_records := fun {n} {h} r _ => ⟨⟨n, h.first.p, r⟩, rfl⟩
  valid := by
    intro n h r q hq _
    change q = LowerRecord.mk n h.first.p r at hq
    subst q
    change h.first.p 0 = 1
    simpa using h.first.sum_one
  handed := by
    intro n h r q hq
    change q = LowerRecord.mk n h.first.p r at hq
    subst q
    rfl
  passed := fun _ _ _ => rfl
  prior_counts := fun _ _ _ _ => by change (1 : ℝ) = 1 / ∑ _ : Fin 1, 1; simp
  carries := by
    intro n h n' h' r r' q q' hn hq hq'
    change q = LowerRecord.mk n h.first.p r at hq
    change q' = LowerRecord.mk n' h'.first.p r' at hq'
    subst q q'
    exact hn

private def link : Link Unit (Fin 1) := ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩
private noncomputable def uniformQ : Belief (Fin 2) := ⟨fun _ => 1 / 2, fun _ => by norm_num, by simp⟩

private noncomputable def seedB : RawB (Fin 2) Bool :=
  ⟨fun _ s s' => if s = 0 ∧ s' = 0 then 3 else 1, fun _ _ _ => by split_ifs <;> norm_num⟩

private def ac : KindCounts (Fin 2) (Two Unit Unit) :=
  ⟨fun _ _ _ => 1, fun _ _ _ => one_pos, fun _ _ => 1, fun _ _ => one_pos⟩

private noncomputable def config : Setup lower Unit Unit (Fin 2) Bool Unit where
  link := link
  outsidePrior := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  fixed := {
    B := fun _ _ _ => 1 / 2
    B_nonneg := fun _ _ _ => by norm_num
    B_rowsum := fun _ _ => by simp
    A := fun _ _ => 1
    A_nonneg := fun _ _ => zero_le_one
    A_colsum := fun _ => by simp
    q₀ := uniformQ.p
    q₀_nonneg := uniformQ.nonneg
    q₀_sum := uniformQ.sum_one }
  habit := Habit.uniform _
  β := ⟨1, one_pos⟩
  ηAC := 1
  hηAC := zero_le_one
  ρAC := .one Bool
  ηB := 1 / 2
  hηB := by norm_num
  ωB := ⟨3 / 4, by norm_num, by norm_num⟩
  test := fun _ => False
  lowerRecords := lowerRecords
  recording := lowerRecording
  ground := fun _ q u => q.enacted = u

private noncomputable def initial : State lower (Fin 2) Bool Unit Unit := ((ac, seedB), 0)
private noncomputable def handed : HandedDown (Fin 2) := ⟨uniformQ⟩

private noncomputable abbrev trial := (config.upper initial.1).trialFrom initial.1.1 handed
private noncomputable abbrev join := outsideJoinOptional (S₂ := Fin 2) (Oe := Unit) link

private theorem likelihood_one (s : Fin 2) (o : ∀ m, Two Unit Unit m) :
    trial.gen.model.A s o = 1 := by
  have h := trial.gen.model.A_colsum s
  rw [Fintype.sum_unique] at h
  simpa only [Unique.eq_default o] using h

private theorem preference_one (t : ℕ) (o : ∀ m, Two Unit Unit m) : trial.gen.C.mass t o = 1 := by
  change (∏ m, ac.preference m (o m)) = 1
  have h (m : Bool) : ac.preference m (o m) = 1 := by
    cases m <;> simp [KindCounts.preference, KindCounts.cTotal, ac]
  simp [h]

private theorem kernel_one (s : Fin 2) (w : Σ m, Two Unit Unit m) :
    join.kernel trial.gen.model.A s w = 1 := by
  change marginal (trial.gen.model.A s) w.1 w.2 = 1
  rw [marginal, Fintype.sum_unique, likelihood_one]
  simp [Unique.eq_default w.2]

private noncomputable def passed (_ : ℕ) : Fin 1 × Option Unit → ℝ :=
  config.wrapped.estimate (c := (0 : ℕ)) (h := ⟨config.wrapped.prior (0 : ℕ)⟩) (false, none)

local notation "κ" => join.kernel trial.gen.model.A
local notation "hκ" => join.kernel_nonneg _ trial.gen.model.A_nonneg
local notation "ξ" => fun t => join.up (passed t)

private theorem live (π : Policy Bool 1) (t : ℕ) : (trial.softBeliefUnder κ hκ ξ π t).isSome :=
  trial.softBeliefUnder_isSome_of_pos κ hκ ξ (fun s w => (kernel_one s w).symm ▸ one_pos) π t

private theorem g_finite (π : Policy Bool 1) :
    ∃ g : ℝ, trial.gFrom (trial.softBeliefUnder κ hκ ξ) π 0 = (g : EReal) := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live π 0)
  unfold Trial.gFrom
  simp only [hb, dif_pos Nat.one_pos, expectedFreeEnergy, horizonEFE_one]
  unfold stepTerm stepRisk
  rw [if_neg (fun ⟨o, _, ho⟩ => by simp [Preference.shift, preference_one] at ho)]
  simp only [← EReal.coe_add, ← EReal.coe_sub]
  exact ⟨_, rfl⟩

private theorem choose_turn : ∃ r : TurnOutput Bool, trial.SoftYields κ hκ ξ 0 Nat.one_pos r := by
  apply trial.exists_softYields κ hκ ξ 0 Nat.one_pos (fun π => trial.softFreeEnergy_ne_bot κ hκ ξ π 0)
  let π : Policy Bool 1 := fun _ => false
  obtain ⟨g, hg⟩ := g_finite π
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live π 0)
  exact ⟨π, one_pos, trial.softFreeEnergy_ne_top_of_some κ hκ ξ π 0 hb, hg ▸ EReal.coe_ne_top g⟩

private noncomputable def output : TurnOutput Bool := Classical.choose choose_turn

private theorem posterior_sum : ∑ π, trial.softPosteriorAt κ hκ ξ output.temperature 0 π = 1 := by
  unfold Trial.softPosteriorAt Trial.posteriorFrom
  have hg (π : Policy Bool 1) : trial.gFrom (trial.softBeliefUnder κ hκ ξ) π 0 ≠ ⊥ := by
    obtain ⟨g, hg⟩ := g_finite π
    exact hg ▸ EReal.coe_ne_bot g
  apply PrecisionExists.sum_toReal_posterior _ _ _ _ (fun π => trial.softFreeEnergy_ne_bot κ hκ ξ π 0) hg
  let π : Policy Bool 1 := fun _ => false
  refine ⟨π, (PrecisionExists.weightOf_ne_zero_iff _ _ _).2 ?_⟩
  obtain ⟨g, hgv⟩ := g_finite π
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live π 0)
  exact ⟨one_ne_zero, trial.softFreeEnergy_ne_top_of_some κ hκ ξ π 0 hb, hgv ▸ EReal.coe_ne_top g⟩

private theorem predicted_one (t : ℕ) (ht : t ≤ 1) (o : ∀ m, Two Unit Unit m) :
    trial.predictedOutcomeAt κ hκ ξ (fun _ => output) t o = 1 := by
  cases t with
  | zero =>
    simp only [Trial.predictedOutcomeAt, likelihood_one, one_mul, Trial.predictedStateAt]
    exact trial.gen.model.q₀_sum
  | succ t =>
    have hz : t = 0 := by omega
    subst t
    simp only [Trial.predictedOutcomeAt, likelihood_one, one_mul, Trial.predictedStateAt, dif_pos Nat.one_pos]
    rw [Finset.sum_comm]
    trans ∑ π, trial.softPosteriorAt κ hκ ξ output.temperature 0 π
    · apply Finset.sum_congr rfl
      intro π _
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [← Finset.sum_mul, trial.gen.model.B_rowsum, one_mul]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live π 0)
      simp only [Trial.softMass, hb, b.sum_one, mul_one, Trial.softPosteriorAt]
    · exact posterior_sum

private noncomputable def stock : StockRun config initial handed where
  passedState := passed
  halt := {
    stop := 1
    stop_le := le_rfl
    turn := fun _ _ => output
    stopTemperature := config.β
    yields := fun t ht => by
      have hz : t = 0 := by omega
      subst t
      exact Classical.choose_spec choose_turn
    settled := (trial.settledFrom_last_iff _ _ _).2 rfl
    not_before := fun _ _ h => h
    met := fun h => (Nat.lt_irrefl _ h).elim }
  predicted := fun _ _ => 1
  predicted_nonneg := fun _ _ => zero_le_one
  predicted_sum := fun _ => by simp
  predicted_eq := fun t ht out hout o => by
    have he : out = fun _ => output := by
      funext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact hout 0 Nat.one_pos
    rw [he]
    exact (predicted_one t ht o).symm
  lowerState := id
  lowerState_zero := rfl
  run := fun _ _ => (output.action, none)
  ascended := fun _ _ => rfl
  carried := fun _ _ => rfl

private noncomputable def actual : Run config initial handed where
  stock := stock
  stepOneRecord := fun _ => ⟨⟨1, _, output.action⟩, rfl, rfl⟩
  stat := expectedStat stock
  stat_eq := rfl

/-- A record naming the opposite action would satisfy the readback for that
label, but cannot be a record of the actual step-1 execution. -/
theorem wrong_enactment_refused :
    ¬ ∃ q, config.recording.Records (stock.run 1 Nat.one_pos).1 q ∧
      config.ground (stock.run 1 Nat.one_pos).1 q (!output.action) := by
  rintro ⟨q, hq, hwrong⟩
  have hactual : q.enacted = output.action := congrArg LowerRecord.enacted hq
  change q.enacted = !output.action at hwrong
  rw [hactual] at hwrong
  have impossible (a : Bool) : a ≠ !a := by cases a <;> decide
  exact impossible _ hwrong

private theorem actual_action : action stock = some output.action := rfl

private theorem unit_likelihood (ξ' : ℕ → (Σ m, Two Unit Unit m) → ℝ) :
    Trial.streamLikelihood κ ξ' = fun _ _ => 1 := by
  funext s t
  simp [Trial.streamLikelihood, softLikelihood, kernel_one]

private theorem seed_norm (u : Bool) (s s' : Fin 2) :
    seedB.norm u s s' = if s = 0 then (if s' = 0 then 3 / 4 else 1 / 4) else 1 / 2 := by
  fin_cases s <;> fin_cases s' <;> norm_num [RawB.norm, seedB, Fin.sum_univ_two]

private theorem actual_marginal₀ :
    trial.softSmoothedMassUpTo κ (fun t => join.up (stock.passedTo t)) 1 (fun _ => output.action) 0 0 = 1 / 2 := by
  unfold Trial.softSmoothedMassUpTo
  rw [unit_likelihood]
  have hb (u : Bool) (s s' : Fin 2) : trial.gen.model.B u s s' = seedB.norm u s s' := rfl
  have hq (s : Fin 2) : trial.gen.model.q₀ s = 1 / 2 := rfl
  norm_num [Smoothing.evidence, Smoothing.fwd, Smoothing.smoothed, Smoothing.bwd, hb, hq,
    seed_norm, Fin.sum_univ_two]

private theorem actual_marginal₁ (s' : Fin 2) :
    trial.softSmoothedMassUpTo κ (fun t => join.up (stock.passedTo t)) 1 (fun _ => output.action) 1 s' =
      if s' = 0 then 5 / 8 else 3 / 8 := by
  unfold Trial.softSmoothedMassUpTo
  rw [unit_likelihood]
  have hb (u : Bool) (s s' : Fin 2) : trial.gen.model.B u s s' = seedB.norm u s s' := rfl
  have hq (s : Fin 2) : trial.gen.model.q₀ s = 1 / 2 := rfl
  fin_cases s' <;> norm_num [Smoothing.evidence, Smoothing.fwd, Smoothing.smoothed, Smoothing.bwd,
    hb, hq, seed_norm, Fin.sum_univ_two]

private theorem actual_pair (s' : Fin 2) :
    actual.stat output.action s' 0 = (if s' = 0 then 5 / 8 else 3 / 8) * (1 / 2) := by
  change expectedStat stock output.action s' 0 = _
  unfold expectedStat
  rw [actual_action]
  change (if output.action = output.action then _ else 0) = _
  rw [if_pos rfl]
  exact congrArg₂ (· * ·) (actual_marginal₁ s') actual_marginal₀

private theorem after_row (s' : Fin 2) :
    (afterB actual).b output.action 0 s' = if s' = 0 then 77 / 32 else 27 / 32 := by
  change (config.level.next actual).1.2.b output.action 0 s' = _
  rw [next_b, actual_pair]
  fin_cases s' <;> norm_num [config, initial, seedB]

/-- Positive control: the next actual trial reads 77/104 instead of the
previous 3/4 on the enacted row, after a real horizon-one stopped run. -/
theorem positive_stop_changes_next_trial :
    actual.stock.halt.stop = 1 ∧
    ((config.upper (config.level.next actual).1).trialFrom
      (config.level.next actual).1.1 handed).gen.model.B output.action 0 0 = 77 / 104 ∧
    trial.gen.model.B output.action 0 0 = 3 / 4 ∧ (77 / 104 : ℝ) ≠ 3 / 4 := by
  refine ⟨rfl, ?_, ?_, by norm_num⟩
  · rw [next_trial_reads_after actual rfl, Fin.sum_univ_two, after_row 0, after_row 1]
    norm_num
  · change seedB.norm output.action 0 0 = _
    simp [seed_norm]

private noncomputable def numbered : LearnedTransitions 2 2 :=
  payload (Equiv.refl (Fin 2)) (Fintype.equivFin Bool).symm actual

private noncomputable def wrongIdx : Fin 2 := Fintype.equivFin Bool (!output.action)

private noncomputable def badPair (u s' s : Fin 2) : ℝ :=
  if (u, s', s) = (wrongIdx, 0, 0) then 1 else numbered.pairMass u s' s

private noncomputable def badCredit : LearnedTransitions 2 2 :=
  { numbered with
    pairMass := badPair
    after := fun u s' s => numbered.omega * numbered.before u s' s + numbered.eta * badPair u s' s }

/-- The extra credit and repaired after table pass arithmetic, but fail the
statistic tie at the concrete other action. -/
theorem unenacted_credit_refused : badCredit.Valid ∧
    ¬ PayloadValidFor (Equiv.refl (Fin 2)) (Fintype.equivFin Bool).symm actual badCredit := by
  have hp := (payload_valid (Equiv.refl (Fin 2)) (Fintype.equivFin Bool).symm actual).1
  refine ⟨⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun _ _ _ => rfl⟩, ?_⟩
  intro hv
  have he := congrFun (congrFun (congrFun hv.2.1 wrongIdx) 0) 0
  change badPair wrongIdx 0 0 = expectedStat stock ((Fintype.equivFin Bool).symm wrongIdx) 0 0 at he
  rw [show badPair wrongIdx 0 0 = 1 by simp [badPair], wrongIdx,
    Equiv.symm_apply_apply] at he
  have hne : some (!output.action) ≠ action stock := by
    rw [actual_action]
    exact fun h => Bool.not_ne_self _ (Option.some.inj h)
  rw [show expectedStat stock (!output.action) 0 0 = 0 from enactedPairMass_off _ _ _ _ _ _ _ hne] at he
  norm_num at he

private noncomputable def badAfter : LearnedTransitions 2 2 :=
  { numbered with after := fun u s' s => if (u, s', s) = (0, 0, 0) then
      numbered.after u s' s + 1 else numbered.after u s' s }

theorem wrong_after_refused :
    ¬ PayloadValidFor (Equiv.refl (Fin 2)) (Fintype.equivFin Bool).symm actual badAfter := by
  intro hv
  have he := congrFun (congrFun (congrFun hv.2.2.2.1 0) 0) 0
  change badAfter.after 0 0 0 = numbered.after 0 0 0 at he
  simp [badAfter] at he

/-- Re-seeding the next B with the original seed fails raw carry. -/
theorem reseed_refused : ¬ RawB.CarriesB (afterB actual) seedB := by
  intro h
  have he := congrFun (congrFun (congrFun h output.action) 0) 0
  change seedB.b output.action 0 0 = (afterB actual).b output.action 0 0 at he
  rw [after_row 0] at he
  norm_num [seedB] at he

private noncomputable def scaled : RawB (Fin 2) Bool where
  b := fun u s s' => if u = output.action ∧ s = 0 then 2 * (afterB actual).b u s s'
    else (afterB actual).b u s s'
  pos := fun u s s' => by
    split_ifs
    · exact mul_pos (by norm_num) ((afterB actual).pos u s s')
    · exact (afterB actual).pos u s s'

/-- Doubling a whole row preserves the normalized B that inference would
read, but fails the raw carry necessary for the next learning update. -/
theorem scaled_row_refused : scaled.norm = (afterB actual).norm ∧ ¬ RawB.CarriesB (afterB actual) scaled := by
  constructor
  · funext u s s'
    by_cases hs : u = output.action ∧ s = 0
    · simp only [RawB.norm, scaled, if_pos hs, ← Finset.mul_sum]
      exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)
    · simp only [RawB.norm, scaled, if_neg hs]
  · intro h
    have he := congrFun (congrFun (congrFun h output.action) 0) 0
    change scaled.b output.action 0 0 = (afterB actual).b output.action 0 0 at he
    simp only [scaled, if_true, after_row 0] at he
    norm_num at he

end Examples


#print axioms next_b
#print axioms next_b_enacted
#print axioms next_b_off
#print axioms next_b_stop_zero
#print axioms next_a
#print axioms next_c
#print axioms next_fixed_de
#print axioms next_trial_reads_after
#print axioms payload_carries
#print axioms next_lower
#print axioms Examples.positive_stop_changes_next_trial
#print axioms Examples.wrong_enactment_refused

end DarkTower.AIF.OutsideKindEnactedB
