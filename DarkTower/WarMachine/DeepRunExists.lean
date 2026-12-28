import DarkTower.WarMachine.ActiveInferenceProfileDeepStopping

/-!
# Existence data for a deep run with a descended habit

The prediction handed down at step `t` reads only observations and upper
turns strictly before `t` (`DarkTower/AIF/Levels.lean:283-314`).  Thus a run
can in principle be assembled from left to right: predict, run the lower
level, pass its estimate up, and then take the upper turn.

This module isolates the exact local existence hypotheses for that assembly.
-/

namespace DarkTower.WarMachine

open DarkTower.AIF
open DarkTower.AIF.PolicyPrecision

universe u

variable {S₂ O₂ U₂ S₁ O₁ U₁ : Type u} {T₂ T₁ : ℕ}
  [Fintype S₂] [DecidableEq S₂] [Fintype O₂] [DecidableEq O₂]
  [Fintype U₂] [DecidableEq U₂] [Fintype S₁] [DecidableEq S₁]
  [Fintype O₁] [DecidableEq O₁] [Fintype U₁] [DecidableEq U₁]
  [Nonempty S₁] [Nonempty O₁]

/-- Every upper soft-input stream admits a turn at every upper step. -/
def UpperTurnExists (L : Link O₂ S₁) (x₂ : Trial S₂ O₂ U₂ T₂) : Prop :=
  ∀ ξ : ℕ → S₁ → ℝ, ∀ t : Fin T₂,
    ∃ out : TurnOutput U₂,
      x₂.SoftYields (L.kernel x₂.gen.model.A)
        (L.kernel_nonneg _ x₂.gen.model.A_nonneg) ξ t.val t.isLt out

/-- The upper-step hypothesis itself supplies the default turn needed to
extend a finite prefix to a total turn stream. -/
theorem UpperTurnExists.nonempty_turnOutput
    {L : Link O₂ S₁} {x₂ : Trial S₂ O₂ U₂ T₂}
    (h : UpperTurnExists L x₂) : Nonempty (TurnOutput U₂) := by
  let t : Fin T₂ := ⟨0, x₂.horizon_pos⟩
  obtain ⟨out, -⟩ := h (fun _ _ => 0) t
  exact ⟨out⟩

/-- Every normalized upper prediction admits a complete lower run after both
the initial state and habit have descended. -/
def LowerRunExists (L : Link O₂ S₁) (LE : HabitLink O₂ (Policy U₁ T₁))
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁) : Prop :=
  ∀ (c : Concentrations S₁ O₁ U₁ T₁) (P : O₂ → ℝ)
    (hP : ∀ o, 0 ≤ P o) (hPsum : ∑ o, P o = 1),
    Nonempty (TrialRun
      ((L.lowerTrialFrom c β₁ hT₁ P hP hPsum).withHabit (LE.descend P hP)))

/-- The canonical predicted outcome is a distribution through the upper
horizon.  Beyond `T₂`, `predictedStateAt` is zero by definition, so no
normalization claim is made there.  This is explicit because no such theorem
is presently exported for `Trial.predictedOutcomeAt`. -/
def PredictedOutcomeIsDistribution (L : Link O₂ S₁)
    (x₂ : Trial S₂ O₂ U₂ T₂) : Prop :=
  ∀ (ξ : ℕ → S₁ → ℝ) (out : Fin T₂ → TurnOutput U₂) (t : ℕ),
    t ≤ T₂ →
    (∀ o, 0 ≤ x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
      (L.kernel_nonneg _ x₂.gen.model.A_nonneg) ξ out t o) ∧
    (∑ o, x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
      (L.kernel_nonneg _ x₂.gen.model.A_nonneg) ξ out t o) = 1

/-- Causality in the exact likelihood used by a linked deep run: changing the
stream and turns at `t` or later cannot change the prediction at `t`. -/
theorem linkedPredictedOutcome_congr_before
    (L : Link O₂ S₁) (x₂ : Trial S₂ O₂ U₂ T₂)
    (ξ ξ' : ℕ → S₁ → ℝ) (out out' : Fin T₂ → TurnOutput U₂) (t : ℕ)
    (hξ : ∀ τ < t, ξ τ = ξ' τ)
    (hout : ∀ τ : Fin T₂, τ.val < t → out τ = out' τ) (o : O₂) :
    x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
        (L.kernel_nonneg _ x₂.gen.model.A_nonneg) ξ out t o =
      x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
        (L.kernel_nonneg _ x₂.gen.model.A_nonneg) ξ' out' t o :=
  x₂.predictedOutcomeAt_congr_before _ _ ξ ξ' out out' t hξ hout o

/-- One step beyond the upper horizon, the canonical predicted state and
therefore every predicted outcome have zero mass. -/
theorem predictedOutcomeAt_succ_horizon_eq_zero
    (L : Link O₂ S₁) (x₂ : Trial S₂ O₂ U₂ T₂)
    (ξ : ℕ → S₁ → ℝ) (out : Fin T₂ → TurnOutput U₂) (o : O₂) :
    x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
      (L.kernel_nonneg _ x₂.gen.model.A_nonneg) ξ out (T₂ + 1) o = 0 := by
  simp [Trial.predictedOutcomeAt, Trial.predictedStateAt]

/-- `YieldsFrom` reads the supplied belief and free-energy functions only at
the turn index itself. -/
theorem yieldsFrom_congr_at
    {S O U : Type u} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] {T : ℕ} (x : Trial S O U T)
    (bel bel' : Policy U T → ℕ → Option (Belief S))
    (F F' : Policy U T → ℕ → EReal) (t : ℕ) (ht : t < T)
    (hb : ∀ π, bel π t = bel' π t) (hF : ∀ π, F π t = F' π t)
    (r : TurnOutput U) :
    x.YieldsFrom bel F t ht r ↔ x.YieldsFrom bel' F' t ht r := by
  simp only [Trial.YieldsFrom, Trial.SettledFrom, Trial.SelectsFrom,
    Trial.actionMassFrom, Trial.precisionErrorFrom, Trial.posteriorFrom,
    Trial.priorFrom, Trial.gFrom, hb, hF]

/-- A soft turn at step `t` reads the soft-input stream only through step
`t`.  Later inputs cannot change either its settled precision or selected
action. -/
theorem softYields_congr_upTo
    {S O U Ω : Type u} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] [Fintype Ω] {T : ℕ}
    (x : Trial S O U T) (K : S → Ω → ℝ) (hK : ∀ s o, 0 ≤ K s o)
    (ξ ξ' : ℕ → Ω → ℝ) (t : ℕ) (ht : t < T)
    (h : ∀ τ ≤ t, ξ τ = ξ' τ) (r : TurnOutput U) :
    x.SoftYields K hK ξ t ht r ↔ x.SoftYields K hK ξ' t ht r := by
  apply yieldsFrom_congr_at x
  · intro π
    exact x.softBeliefUnder_congr_upTo K hK ξ ξ' π t h
  · intro π
    exact x.softFreeEnergy_congr_upTo K hK ξ ξ' π t h

/-- Forward bound form used when extending a finite run prefix. -/
theorem softYields_of_congr_upTo
    {S O U Ω : Type u} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
    [Fintype U] [DecidableEq U] [Fintype Ω] {T : ℕ}
    (x : Trial S O U T) (K : S → Ω → ℝ) (hK : ∀ s o, 0 ≤ K s o)
    (ξ ξ' : ℕ → Ω → ℝ) (t : ℕ) (ht : t < T)
    (h : ∀ τ ≤ t, ξ τ = ξ' τ) (r : TurnOutput U)
    (hr : x.SoftYields K hK ξ t ht r) :
    x.SoftYields K hK ξ' t ht r :=
  (softYields_congr_upTo x K hK ξ ξ' t ht h r).mp hr

/-- The precise existence claim to be discharged by finite prefix recursion.
It is kept as a genuine proposition until that recursion is packaged without
adding an inhabitance assumption for upper turn outputs. -/
def DeepRunWithHabitExists (L : Link O₂ S₁)
    (LE : HabitLink O₂ (Policy U₁ T₁)) (x₂ : Trial S₂ O₂ U₂ T₂)
    (c₁ : Concentrations S₁ O₁ U₁ T₁) (β₁ : PolicyTemperature)
    (hT₁ : 0 < T₁) : Prop :=
  Nonempty (DeepRunWithHabit L LE x₂ c₁ β₁ hT₁)

/-- P-RUN-1's constructor statement.  Its hypotheses are local: upper and
lower runs are supplied one step at a time, while the third states the
normalization currently missing from the API, only through the upper horizon
where the deep-run record requires agreement with the canonical prediction. -/
def NonemptyDeepRunWithHabitStatement : Prop :=
  ∀ (L : Link O₂ S₁) (LE : HabitLink O₂ (Policy U₁ T₁))
    (x₂ : Trial S₂ O₂ U₂ T₂) (c₁ : Concentrations S₁ O₁ U₁ T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁),
    UpperTurnExists L x₂ →
      LowerRunExists (S₁ := S₁) (O₁ := O₁) (U₁ := U₁) L LE β₁ hT₁ →
      PredictedOutcomeIsDistribution L x₂ →
        DeepRunWithHabitExists L LE x₂ c₁ β₁ hT₁

namespace DeepRunWithHabitExists

/-- Total streams used while assembling a run from left to right. -/
structure Streams (S₁ U₂ : Type u) (T₂ : ℕ) where
  passed : ℕ → S₁ → ℝ
  turns : Fin T₂ → TurnOutput U₂

variable (L : Link O₂ S₁) (LE : HabitLink O₂ (Policy U₁ T₁))
  (x₂ : Trial S₂ O₂ U₂ T₂) (c₁ : Concentrations S₁ O₁ U₁ T₁)
  (β₁ : PolicyTemperature) (hT₁ : 0 < T₁)
  (hUpper : UpperTurnExists L x₂)
  (hLower : LowerRunExists (S₁ := S₁) (O₁ := O₁) (U₁ := U₁) L LE β₁ hT₁)
  (hDist : PredictedOutcomeIsDistribution L x₂)

private noncomputable def prediction (s : Streams S₁ U₂ T₂) (n : ℕ) : O₂ → ℝ :=
  x₂.predictedOutcomeAt (L.kernel x₂.gen.model.A)
    (L.kernel_nonneg _ x₂.gen.model.A_nonneg) s.passed s.turns (min n T₂)

private theorem prediction_nonneg
    (hDist : PredictedOutcomeIsDistribution L x₂)
    (s : Streams S₁ U₂ T₂) (n : ℕ) :
    ∀ o, 0 ≤ prediction L x₂ s n o :=
  (hDist s.passed s.turns (min n T₂) (Nat.min_le_right _ _)).1

private theorem prediction_sum
    (hDist : PredictedOutcomeIsDistribution L x₂)
    (s : Streams S₁ U₂ T₂) (n : ℕ) :
    ∑ o, prediction L x₂ s n o = 1 :=
  (hDist s.passed s.turns (min n T₂) (Nat.min_le_right _ _)).2

private noncomputable def lowerRunAt (s : Streams S₁ U₂ T₂) (n : ℕ) : TrialRun
    ((L.lowerTrialFrom c₁ β₁ hT₁ (prediction L x₂ s n)
      (prediction_nonneg (L := L) (x₂ := x₂) hDist s n)
      (prediction_sum (L := L) (x₂ := x₂) hDist s n)).withHabit
        (LE.descend (prediction L x₂ s n)
          (prediction_nonneg (L := L) (x₂ := x₂) hDist s n))) :=
  Classical.choice (hLower c₁ (prediction L x₂ s n)
    (prediction_nonneg (L := L) (x₂ := x₂) hDist s n)
    (prediction_sum (L := L) (x₂ := x₂) hDist s n))

private noncomputable def lowerRunOfEq (s : Streams S₁ U₂ T₂) (n : ℕ)
    (P' : O₂ → ℝ) (hP' : ∀ o, 0 ≤ P' o) (hPsum' : ∑ o, P' o = 1)
    (heq : P' = prediction L x₂ s n) : TrialRun
      ((L.lowerTrialFrom c₁ β₁ hT₁ P' hP' hPsum').withHabit (LE.descend P' hP')) := by
  subst P'
  exact lowerRunAt (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁) (β₁ := β₁)
    (hT₁ := hT₁) hLower hDist s n

private theorem lowerRunOfEq_estimate (s : Streams S₁ U₂ T₂) (n : ℕ)
    (P' : O₂ → ℝ) (hP' : ∀ o, 0 ≤ P' o) (hPsum' : ∑ o, P' o = 1)
    (heq : P' = prediction L x₂ s n) :
    (lowerRunOfEq L LE x₂ c₁ β₁ hT₁ hLower hDist s n P' hP' hPsum' heq).stateEstimate 0 =
      (lowerRunAt (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁) (β₁ := β₁)
        (hT₁ := hT₁) hLower hDist s n).stateEstimate 0 := by
  subst P'
  rfl

private noncomputable def advance (n : ℕ) (s : Streams S₁ U₂ T₂) : Streams S₁ U₂ T₂ :=
  let ξ := Function.update s.passed n
    ((lowerRunAt (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁) (β₁ := β₁)
      (hT₁ := hT₁) hLower hDist s n).stateEstimate 0)
  let out := if hn : n < T₂ then
    Function.update s.turns ⟨n, hn⟩
      (Classical.choose (hUpper ξ ⟨n, hn⟩))
  else s.turns
  ⟨ξ, out⟩

private noncomputable def stages
    (hUpper : UpperTurnExists L x₂)
    (hLower : LowerRunExists (S₁ := S₁) (O₁ := O₁) (U₁ := U₁) L LE β₁ hT₁)
    (hDist : PredictedOutcomeIsDistribution L x₂) : ℕ → Streams S₁ U₂ T₂
  | 0 =>
      ⟨fun _ _ => 0,
        fun _ => Classical.choice (UpperTurnExists.nonempty_turnOutput hUpper)⟩
  | n + 1 => advance (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁) (β₁ := β₁)
      (hT₁ := hT₁) hUpper hLower hDist n
      (stages hUpper hLower hDist n)

private theorem advance_passed_of_ne (n k : ℕ) (s : Streams S₁ U₂ T₂) (h : k ≠ n) :
    (advance (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁) (β₁ := β₁)
      (hT₁ := hT₁) hUpper hLower hDist n s).passed k = s.passed k := by
  simp [advance, Function.update, h]

private theorem advance_turns_of_ne (n : ℕ) (k : Fin T₂) (s : Streams S₁ U₂ T₂)
    (h : k.val ≠ n) :
    (advance (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁) (β₁ := β₁)
      (hT₁ := hT₁) hUpper hLower hDist n s).turns k = s.turns k := by
  simp only [advance]
  split_ifs with hn
  · have hk : k ≠ (⟨n, hn⟩ : Fin T₂) := fun he => h (congrArg Fin.val he)
    simp [Function.update, hk]
  · rfl

private theorem stages_passed_stable {m n k : ℕ} (hmn : m ≤ n) (hk : k < m) :
    (stages L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist n).passed k =
      (stages L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist m).passed k := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [stages, advance_passed_of_ne (L := L) (LE := LE) (x₂ := x₂)
        (c₁ := c₁) (β₁ := β₁) (hT₁ := hT₁) hUpper hLower hDist]
      · exact ih
      · exact Nat.ne_of_lt (lt_of_lt_of_le hk hmn)

private theorem stages_turns_stable {m n : ℕ} (k : Fin T₂) (hmn : m ≤ n) (hk : k.val < m) :
    (stages L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist n).turns k =
      (stages L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist m).turns k := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      rw [stages, advance_turns_of_ne (L := L) (LE := LE) (x₂ := x₂)
        (c₁ := c₁) (β₁ := β₁) (hT₁ := hT₁) hUpper hLower hDist]
      · exact ih
      · exact Nat.ne_of_lt (lt_of_lt_of_le hk hmn)

private theorem advance_passed_eq (n : ℕ) (s : Streams S₁ U₂ T₂) :
    (advance (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁) (β₁ := β₁)
      (hT₁ := hT₁) hUpper hLower hDist n s).passed n =
      (lowerRunAt (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁) (β₁ := β₁)
        (hT₁ := hT₁) hLower hDist s n).stateEstimate 0 := by
  simp [advance, Function.update]

private theorem advance_yields (n : ℕ) (hn : n < T₂) (s : Streams S₁ U₂ T₂) :
    x₂.SoftYields (L.kernel x₂.gen.model.A)
      (L.kernel_nonneg _ x₂.gen.model.A_nonneg)
      (advance (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁) (β₁ := β₁)
        (hT₁ := hT₁) hUpper hLower hDist n s).passed n hn
      ((advance (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁) (β₁ := β₁)
        (hT₁ := hT₁) hUpper hLower hDist n s).turns ⟨n, hn⟩) := by
  simpa only [advance, dif_pos hn, Function.update_self] using
    Classical.choose_spec (hUpper
      (Function.update s.passed n
        ((lowerRunAt (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁) (β₁ := β₁)
          (hT₁ := hT₁) hLower hDist s n).stateEstimate 0)) ⟨n, hn⟩)

/-- Under local existence of every upper turn and descended lower run, and
normalization of every canonical upper prediction, a full deep run with a
descended habit exists. -/
theorem nonemptyDeepRunWithHabit
    (L : Link O₂ S₁) (LE : HabitLink O₂ (Policy U₁ T₁))
    (x₂ : Trial S₂ O₂ U₂ T₂) (c₁ : Concentrations S₁ O₁ U₁ T₁)
    (β₁ : PolicyTemperature) (hT₁ : 0 < T₁)
    (hUpper : UpperTurnExists L x₂)
    (hLower : LowerRunExists (S₁ := S₁) (O₁ := O₁) (U₁ := U₁) L LE β₁ hT₁)
    (hDist : PredictedOutcomeIsDistribution L x₂) :
    Nonempty (DeepRunWithHabit L LE x₂ c₁ β₁ hT₁) := by
  let ss := stages L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist
  let final : Streams S₁ U₂ T₂ := ss (T₂ + 1)
  let P : ℕ → O₂ → ℝ := fun t => prediction L x₂ final t
  have hP : ∀ t o, 0 ≤ P t o := fun t => prediction_nonneg
    (L := L) (x₂ := x₂) hDist final t
  have hPsum : ∀ t, ∑ o, P t o = 1 := fun t => prediction_sum
    (L := L) (x₂ := x₂) hDist final t
  let getRun : ∀ t : Fin (T₂ + 1), TrialRun
      ((L.lowerTrialFrom c₁ β₁ hT₁ (P t.val) (hP t.val) (hPsum t.val)).withHabit
        (LE.descend (P t.val) (hP t.val))) := fun t => by
    let st := ss t.val
    have ht : t.val ≤ T₂ := Nat.lt_succ_iff.mp t.isLt
    have hp : prediction L x₂ st t.val = P t.val := by
      funext o
      change prediction L x₂ st t.val o = prediction L x₂ final t.val o
      simp only [prediction, Nat.min_eq_left ht]
      exact linkedPredictedOutcome_congr_before L x₂ st.passed final.passed st.turns
        final.turns t.val
        (fun τ hτ => (stages_passed_stable L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist
          (m := t.val) (n := T₂ + 1) (Nat.le_of_lt t.isLt) hτ).symm)
        (fun τ hτ => (stages_turns_stable L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist τ
          (m := t.val) (n := T₂ + 1) (Nat.le_of_lt t.isLt) hτ).symm) o
    exact lowerRunOfEq L LE x₂ c₁ β₁ hT₁ hLower hDist st t.val (P t.val)
      (hP t.val) (hPsum t.val) hp.symm
  refine ⟨{
    passedState := final.passed
    out := final.turns
    yields := ?_
    predicted := P
    predicted_nonneg := hP
    predicted_sum := hPsum
    predicted_eq := fun t ht o => by simp [P, prediction, Nat.min_eq_left ht]
    lower := fun _ => c₁
    lower_zero := rfl
    run := getRun
    ascended := ?_ }⟩
  · intro t
    let st := ss t.val
    let next := ss (t.val + 1)
    have hy := advance_yields L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist t.val t.isLt st
    have hnext : next = advance (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁)
        (β₁ := β₁) (hT₁ := hT₁) hUpper hLower hDist t.val st := by
      rfl
    rw [← hnext] at hy
    have hturn : final.turns t = next.turns t :=
      stages_turns_stable L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist t
        (Nat.succ_le_succ (Nat.le_of_lt t.isLt)) (Nat.lt_succ_self t.val)
    rw [hturn]
    apply softYields_of_congr_upTo x₂ _ _ next.passed final.passed t.val t.isLt _
      (next.turns t) hy
    intro τ hτ
    exact (stages_passed_stable L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist
      (Nat.succ_le_succ (Nat.le_of_lt t.isLt)) (Nat.lt_succ_of_le hτ)).symm
  · intro t
    let st := ss t.val
    have hfinal : final.passed t.val = (ss (t.val + 1)).passed t.val :=
      stages_passed_stable L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist
        (Nat.succ_le_iff.mpr t.isLt) (Nat.lt_succ_self t.val)
    rw [hfinal]
    change (ss (t.val + 1)).passed t.val = (getRun t).stateEstimate 0
    rw [show ss (t.val + 1) = advance (L := L) (LE := LE) (x₂ := x₂) (c₁ := c₁)
      (β₁ := β₁) (hT₁ := hT₁) hUpper hLower hDist t.val st from rfl,
      advance_passed_eq L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist]
    exact (lowerRunOfEq_estimate L LE x₂ c₁ β₁ hT₁ hLower hDist st t.val
      (P t.val) (hP t.val) (hPsum t.val) (by
        funext o
        change prediction L x₂ final t.val o = prediction L x₂ st t.val o
        simp only [prediction, Nat.min_eq_left (Nat.lt_succ_iff.mp t.isLt)]
        exact (linkedPredictedOutcome_congr_before L x₂ st.passed final.passed st.turns
          final.turns t.val
          (fun τ hτ => (stages_passed_stable L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist
            (m := t.val) (n := T₂ + 1) (Nat.le_of_lt t.isLt) hτ).symm)
          (fun τ hτ => (stages_turns_stable L LE x₂ c₁ β₁ hT₁ hUpper hLower hDist τ
            (m := t.val) (n := T₂ + 1) (Nat.le_of_lt t.isLt) hτ).symm) o).symm)).symm

end DeepRunWithHabitExists

#print axioms linkedPredictedOutcome_congr_before
#print axioms predictedOutcomeAt_succ_horizon_eq_zero
#print axioms yieldsFrom_congr_at
#print axioms softYields_congr_upTo
#print axioms softYields_of_congr_upTo
#print axioms DeepRunWithHabitExists.nonemptyDeepRunWithHabit

end DarkTower.WarMachine
