import DarkTower.WarMachine.LifecycleJointFixtureTyped
import DarkTower.WarMachine.LifecycleUpperPublished

/-! # Answered head of the prepared lifecycle stack (J3)

The answered head satisfies the five record contracts jointly. Its actual
numeric successor is carried at ε = 0; the successor's typed attachment and
ledger/publication extension are not asserted here. Singleton upper with one
policy, one prepared fixture, not a general existence result. Live count 0 of 1.
-/

namespace DarkTower.WarMachine.LifecycleJointFixtureStack

open scoped BigOperators
open DarkTower.AIF PolicyPrecision PolicyRollout PolicyHorizon Modalities
  OutsideKindRecord OutsideKindEnactedB OutsideKindRecordOfRun
open LifecycleJointFixture LifecycleJointFixtureTyped
open LifecycleUpper LifecycleUpperOutside LifecycleUpperOperator LifecycleUpperTransitionRec
open LifecycleAnswerRule LifecycleAnswerRuleRec LifecycleUpperPublished
open LifecycleClickRecordTol LifecycleTurn

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

local instance : NeZero L := ⟨by decide⟩
local instance : NeZero E := ⟨by decide⟩
local instance : NeZero S := ⟨by decide⟩
local instance : NeZero O := ⟨by decide⟩
local instance : Subsingleton (Fin A) := by
  have h : A = 1 := by decide
  exact h ▸ (inferInstance : Subsingleton (Fin 1))

abbrev field := LifecycleJointFixtureTyped.field
abbrev setup := LifecycleJointFixtureTyped.setup

def request0 : PendingRequest := ⟨⟨0, 0, "r"⟩, LifecycleProperties.goodReturnRequest⟩
def request1 : PendingRequest := ⟨⟨0, 1, "r"⟩, LifecycleProperties.goodReturnRequest⟩
def answer : AnswerReceipt I := ⟨request0.key, (0, .holds)⟩

def outside0 (t : ℕ) : Option (Supplied (Fin E)) :=
  if t = 1 then some (numberedAnswer answer.answer) else none

abbrev upper0 : LifecycleRecord I := record outside0
abbrev trial0 : Trials upper0 := fun t _ => Xₜ t.val

def steps0 : TypedStepsRec field 0 upper0 trial0 := typedStepsFor outside0

def receipts0 (t : Fin 2) (_ : Active upper0 t) : Option (AnswerReceipt I) :=
  if t = 1 then some answer else none

def retained0 : RetainedRunRec field 0 upper0 trial0 where
  steps := steps0
  receipt := receipts0
  incoming := []
  final := [request1]

private theorem active0 : Active upper0 0 := Nat.zero_le _
theorem active1 : Active upper0 1 := record_active outside0

private def event0 : Event I := steps0.event receipts0 0 active0
private def event1 : Event I := steps0.event receipts0 1 active1

private theorem events0 : retained0.ledgerRec.events = ⟨event0, some event1⟩ := by
  change steps0.events receipts0 = _
  unfold TypedStepsRec.events
  rw [dif_pos active1]
  rfl

theorem outside0_match (t : Fin 2) : upper0.outside t = outside0 t.val := by
  have ht : t.val ≤ (run outside0).stock.halt.stop := by change t.val ≤ 1; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, observed, _⟩ := record_records outside0
  exact (observed t ht).2.2.1

theorem issues_slot_zero : advance 0 0 event0 [] = some [request0] := rfl

theorem slot_one_consumes_prior : afterReceipt event1 [request0] = some [] := rfl

theorem slot_one_issues_new : advance 0 1 event1 [request0] = some [request1] := rfl

theorem request_keys_distinct : request0.key ≠ request1.key := by decide

private theorem firstStepOk : StepAnswerOk field event0 [] (upper0.outside 0) := by
  refine ⟨?_, ?_⟩
  · rw [outside0_match]; rfl
  · intro x hx
    cases hx

private theorem secondStepOk : StepAnswerOk field event1 [request0] (upper0.outside 1) := by
  refine ⟨?_, ?_⟩
  · rw [outside0_match]; rfl
  · intro x hx
    have he : some answer = some x := hx
    obtain rfl := Option.some.inj he.symm
    refine ⟨?_, rfl, ?_⟩
    · change "r" ∈ ["r"]
      exact List.mem_cons_self
    · constructor
      · intro o ho; cases ho
      · rintro other crumb (ho | ho) <;> cases ho

theorem run0_fold : retained0.ledgerRec.events.fold 0 retained0.incoming = some retained0.final := by
  rw [events0]
  rfl

theorem run0_projection : RunAnswerOk field 0 retained0.ledgerRec upper0.outside := by
  refine ⟨?_, ?_, run0_fold⟩
  · rw [events0]
    exact firstStepOk
  · intro second h
    rw [events0] at h
    obtain rfl := Option.some.inj h.symm
    exact ⟨[request0], issues_slot_zero, secondStepOk⟩

theorem run0_history : LedgerHistoryRec retained0 0 [] :=
  .first ⟨rfl, run0_fold, trivial⟩

theorem run0_answer : AnswerRuleOkRec retained0 0 :=
  of_records_rec retained0 0 rfl ⟨[], run0_history⟩ run0_projection

theorem run0_link : retained0.ledgerRec.onEntry 0 1 = some [request0] ∧
    retained0.receipt 1 active1 = some answer ∧
    upper0.outside 1 = some (numberedAnswer answer.answer) ∧
    request0 ∈ [request0] ∧ request0.key = answer.forRequest ∧
    field.residual answer.answer.1 = request0.key.residual ∧
    IssuedAndUnconsumed request0 (retained0.ledgerRec.events.earlier 0 1 []) := by
  refine ⟨?_, rfl, (outside0_match 1).trans rfl, List.mem_cons_self, rfl, rfl, ?_⟩
  · unfold RunLedger.onEntry
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0), events0]
    exact issues_slot_zero
  · rw [events0]
    change IssuedAndUnconsumed request0 [⟨0, 0, event0⟩]
    apply IssuedAndUnconsumed.issued
    change request0 ∈ [request0]
    exact List.mem_cons_self

/-- For a singleton the one public residual reads the actual filtered estimate. -/
def publishMap (upper : LifecycleRecord I) (t : Fin 2) (_ : ResidualId) : ℝ :=
  ((filtered upper t).map (fun q => holdsShare q 0)).getD 0

theorem publication_reads {upper : LifecycleRecord I} {tr : Trials upper}
    (r : RetainedRunRec field 0 upper tr) : PublicationReads field upper (publishMap upper) := by
  intro t ht
  obtain ⟨q, hq⟩ := filtered_active r t ht
  refine ⟨q, hq, ?_⟩
  intro c
  have hc : c = 0 := Subsingleton.elim _ _
  subst c
  simp [publishMap, hq]

def published0 : PublishedRec field 0 upper0 trial0 := ⟨retained0, publishMap upper0⟩

theorem run0_published : PublishedOkRec published0 0 :=
  ⟨run0_answer, publication_reads retained0⟩

theorem run0_execution :
    ∃ u, Nonempty (ExecutionRec setup (trial0 1 active1) 0 upper0 (lowerRecord 1) u) :=
  steps0.toExecutionRec setup active1

/-- The same answered head has all five predicates, at the declared cap. The
successor and checked history extension are separate obligations. -/
theorem answered_head_joint : upper0.ValidCapped epsilonMax 0 ∧ CertifiedEnactment upper0 ∧
    Nonempty (TypedStepsRec field 0 upper0 trial0) ∧
    (∃ u, Nonempty (ExecutionRec setup (trial0 1 active1) 0 upper0 (lowerRecord 1) u)) ∧
    AnswerRuleOkRec retained0 0 ∧ PublishedOkRec published0 0 :=
  ⟨steps0.capped, record_certified outside0, ⟨steps0⟩, run0_execution, run0_answer, run0_published⟩

/-- The starting state for the next numeric run is the actual callback on the
answered run; no post-learning tables are fitted or copied from the seed. -/
def successorState := cfg.level.next (run outside0)

abbrev successorTrial := (cfg.upper successorState.1).trialFrom successorState.1.1 handed

theorem successor_raw_tables : successorState.1.1 = upper0.after ∧
    successorState.1.2 = upper0.bAfter ∧ successorState.2 = (lowerState 2).val := by
  have h := record_records outside0
  exact ⟨h.2.2.2.2.1.symm, h.2.2.2.2.2.2.1.symm, rfl⟩

theorem successor_B_reads_after (u : Fin A) (s s' : Fin S) :
    successorTrial.gen.model.B u s s' = upper0.bAfter.b u s s' / ∑ z, upper0.bAfter.b u s z := by
  change successorState.1.2.norm u s s' = _
  rw [successor_raw_tables.2.1]
  rfl

theorem successor_fixed_DE :
    successorTrial.gen.model.q₀ = LifecycleJointFixture.X.gen.model.q₀ ∧
    successorTrial.gen.E = LifecycleJointFixture.X.gen.E := ⟨rfl, rfl⟩

def answerCell : Fin E := (outcomeNumbering (ι := I) false).symm answer.answer

private theorem numbered_at (i : Fin E) :
    (numberedAnswer answer.answer).vec i = if i = answerCell then 1 else 0 := by
  change answerVector answer.answer ((outcomeNumbering (ι := I) false) i) = _
  unfold answerVector
  let f : Fin E ≃ OperatorOutcome I := outcomeNumbering false
  change (if f i = answer.answer then (1 : ℝ) else 0) = _
  have he : f i = answer.answer ↔ i = answerCell := by
    change f i = answer.answer ↔ i = f.symm answer.answer
    rw [Equiv.eq_symm_apply]
  simp only [he]

theorem successor_outside_counts (i : Fin E) :
    successorState.1.1.c false i = 1 + if i = answerCell then 1 else 0 := by
  have hl := (record_valid outside0).upper.learn_c false i
  have hv0 : upper0.vec 0 false i = 0 := upper0.absent_vec 0 ((outside0_match 0).trans rfl) i
  have hv1 : upper0.vec 1 false i = (numberedAnswer answer.answer).vec i := by
    change optionalOutsideVector (upper0.outside 1) i = _
    rw [outside0_match]
    rfl
  change successorState.1.1.c false i = 1 * 1 + 1 * ∑ t : Fin 2, upper0.vec t false i at hl
  rw [hl, Fin.sum_univ_two, hv0, hv1, numbered_at]
  ring

theorem successor_outside_preference (i : Fin E) :
    successorState.1.1.preference false i = if i = answerCell then 2/3 else 1/3 := by
  have hc : Fintype.card (Fin E) = 2 := by decide
  have hz : successorState.1.1.cTotal false = 3 := by
    change (∑ i : Fin E, successorState.1.1.c false i) = _
    simp only [successor_outside_counts, Finset.sum_add_distrib]
    have h₁ : (∑ _ : Fin E, (1 : ℝ)) = 2 := by
      simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
      norm_num
    have h₂ : (∑ j : Fin E, if j = answerCell then (1 : ℝ) else 0) = 1 := by
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [h₁, h₂]
    norm_num
  unfold KindCounts.preference
  rw [successor_outside_counts, hz]
  split_ifs <;> norm_num

private theorem raw0_constant (s s' : Fin S) (w : Tagged L E) :
    upper0.rawKernel s w = upper0.rawKernel s' w := by
  obtain ⟨m, o⟩ := w
  cases m <;> rfl

private theorem raw0_pos (s : Fin S) (w : Tagged L E) : 0 < upper0.rawKernel s w :=
  div_pos (upper0.before.a_pos _ _ _) (upper0.before.aTotal_pos _ _)

private theorem recorded_lik0 (t : Fin 2) (l : Fin S → ℝ)
    (hl : upper0.recordedLikelihood t = some l) :
    (∀ s, l s = l 0) ∧ 0 < l 0 := by
  have ha : t ≤ upper0.core.stop := by
    have hs := active1
    change 1 ≤ upper0.core.stop.val at hs
    exact Fin.le_def.mpr (by omega)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (((record_valid outside0).upper.run.step_iff t).mpr ha)
  rw [Record.recordedLikelihood, hr, (record_valid outside0).upper.receipt t ha] at hl
  change some (softLikelihood (fun s i => upper0.rawKernel s (upper0.tagged i))
    (fun i => upper0.vec t (upper0.tagged i).1 (upper0.tagged i).2)) = some l at hl
  obtain rfl := Option.some.inj hl.symm
  refine ⟨fun s => ?_, ?_⟩
  · unfold softLikelihood
    exact Finset.prod_congr rfl fun i _ => congrArg (fun k : ℝ => k ^ upper0.vec t
      (upper0.tagged i).1 (upper0.tagged i).2) (raw0_constant s 0 (upper0.tagged i))
  · unfold softLikelihood
    exact Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (raw0_pos 0 (upper0.tagged i)) _

private theorem D0_sum : ∑ s, handed.first.p s = 1 := handed.first.sum_one

private theorem b0_norm (u : Fin A) (s s' : Fin S) : upper0.bBefore.norm u s s' = handed.first.p s' := by
  change handed.first.p s' / ∑ z, handed.first.p z = _
  rw [D0_sum, div_one]

private theorem D0_initial : upper0.initial = handed.first.p := by
  unfold Record.initial
  rw [(record_records outside0).2.2.1]
  rfl

private theorem upper0_pair (a : Fin A) (s s' : Fin S) :
    upper0.B.pairMass a s' s = handed.first.p s' * handed.first.p s := by
  obtain ⟨u, _, hu, _, _⟩ := (record_certified outside0).1 active1
  have ha : a = u := Subsingleton.elim _ _
  subst u
  obtain ⟨r, l₀, l₁, hr, h₀, h₁, hc⟩ := (record_b_valid outside0).pair a hu
  have hD := ((record_valid outside0).upper.model 0 r hr).2.2.2.1
  have hB := ((record_valid outside0).upper.model 0 r hr).2.2.1
  have hB' : ∀ u s s', r.B u s s' = handed.first.p s' := by
    intro u s s'
    rw [hB, b0_norm]
  rw [PairInputs.checks_zero_iff] at hc
  rw [hc s' s]
  obtain ⟨hl₀, hp₀⟩ := recorded_lik0 0 l₀ h₀
  obtain ⟨hl₁, hp₁⟩ := recorded_lik0 1 l₁ h₁
  simp only [PairInputs.pair, PairInputs.forward₀, PairInputs.forward₁, hD, D0_initial,
    hB', hl₀, hl₁, ← Finset.mul_sum, ← Finset.sum_mul, D0_sum, mul_one, one_mul]
  field_simp [hp₀.ne', hp₁.ne']

/-- The raw B update is nontrivial but multiplies each incoming row by a
positive source-dependent factor, so it preserves the normalized rows. -/
theorem successor_raw_B (u : Fin A) (s s' : Fin S) :
    successorState.1.2.b u s s' = handed.first.p s' + handed.first.p s' * handed.first.p s := by
  rw [successor_raw_tables.2.1]
  have hb := (record_b_valid outside0)
  rw [← hb.after_eq u s s', hb.table.2.2.2.2, hb.before_eq u s s', hb.rates.1, hb.rates.2, upper0_pair]
  change (1 : ℝ) * handed.first.p s' + 1 * (handed.first.p s' * handed.first.p s) = _
  ring

theorem successor_B (u : Fin A) (s s' : Fin S) :
    successorTrial.gen.model.B u s s' = handed.first.p s' := by
  rw [successor_B_reads_after]
  simp_rw [← successor_raw_tables.2.1, successor_raw_B]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, D0_sum, one_mul]
  have hp : 0 < 1 + handed.first.p s := by linarith [handed.first.nonneg s]
  field_simp [hp.ne']

private theorem stop0_val : upper0.core.stop = 1 := by
  apply Fin.ext
  exact (record_records outside0).2.1

private theorem upper_steps (t : Fin 2) : ∃ r, upper0.core.step t = some r := by
  apply Option.isSome_iff_exists.mp
  apply ((record_valid outside0).upper.run.step_iff t).mpr
  rw [stop0_val]
  exact Fin.le_def.mpr (by omega)

private theorem receipt0_data (t : Fin 2) : ∃ l : Fin S → ℝ, ∃ rc,
    upper0.core.rcv t = some rc ∧
    (∀ r : StepRecord P S O A 1, r.likOf rc = some l) ∧
    (∀ s, l s = l 0) ∧ 0 < l 0 := by
  let K (s : Fin S) i := upper0.rawKernel s (upper0.tagged i)
  let xi i := upper0.vec t (upper0.tagged i).1 (upper0.tagged i).2
  let rc : Rcv S O := .soft _ K xi 0
  let l := softLikelihood K xi
  have ht : t ≤ upper0.core.stop := by rw [stop0_val]; exact Fin.le_def.mpr (by omega)
  have hrc : upper0.core.rcv t = some rc := (record_valid outside0).upper.receipt t ht
  obtain ⟨r, hr⟩ := upper_steps t
  have hl : upper0.recordedLikelihood t = some l := by
    rw [Record.recordedLikelihood, hr, hrc]
    rfl
  exact ⟨l, rc, hrc, fun _ => rfl, recorded_lik0 t l hl⟩

private theorem absExact {x y : ℝ} (h : |x-y| ≤ 0) : x = y := sub_eq_zero.mp (abs_nonpos_iff.mp h)
private theorem distTotal {n : ℕ} {p : Fin n → ℝ} (h : IsDist 0 p) : ∑ s, p s = 1 := absExact h.2

private theorem belief_constant_lik (r : StepRecord P S O A 1) (l : Fin S → ℝ)
    (h : r.BeliefValidWith l 0) (hl : ∀ s, l s = l 0) (hp : 0 < l 0)
    (p : Fin P) (pr : Fin S → ℝ) (hpr : r.priorUnder p = some pr) : r.belief p = some pr := by
  have hZ : StepRecord.evidenceWith l pr = l 0 := by
    simp only [StepRecord.evidenceWith, hl, ← Finset.mul_sum, distTotal (h.prior_dist p pr hpr), mul_one]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((h.belief_iff p).mpr ⟨pr, hpr, hZ.symm ▸ hp⟩)
  have he : b = pr := by
    funext s
    rw [absExact (h.bayes p pr b hpr hb s), hl, hZ]
    field_simp [hp.ne']
  exact he ▸ hb

theorem head_terminal_smoothed (s : Fin S) : upper0.core.smoothedAt 1 s = handed.first.p s := by
  let v := (record_valid outside0).upper
  obtain ⟨r₀, hr₀⟩ := upper_steps 0
  obtain ⟨r₁, hr₁⟩ := upper_steps 1
  obtain ⟨l₀, rc₀, hrc₀, hh₀, hl₀, hp₀⟩ := receipt0_data 0
  obtain ⟨l₁, rc₁, hrc₁, hh₁, hl₁, hp₁⟩ := receipt0_data 1
  have hstop : (0 : Fin 2) < upper0.core.stop := stop0_val.symm ▸ (by decide : (0 : Fin 2) < 1)
  have hs₁ := v.run.atStop r₁ rc₁ (stop0_val.symm ▸ hr₁) (stop0_val.symm ▸ hrc₁)
  have hb₀ := (v.run.before 0 r₀ rc₀ hstop hr₀ hrc₀).belief
  have hb₁ := hs₁.belief
  unfold StepRecord.BeliefValidRcv at hb₀ hb₁
  rw [hh₀] at hb₀
  rw [hh₁] at hb₁
  have hi : r₀.step.val = 0 := congrArg Fin.val (v.run.index _ _ hr₀)
  have hd := (v.model 0 r₀ hr₀).2.2.2.1.trans D0_initial
  have hB := (v.model 0 r₀ hr₀).2.2.1
  have hpost (p : Fin P) : r₁.belief p = some handed.first.p := by
    have hd₀ : r₀.priorUnder p = some handed.first.p := ((hb₀.first hi p).1).trans (congrArg some hd)
    have hb := belief_constant_lik r₀ l₀ hb₀ hl₀ hp₀ p _ hd₀
    obtain ⟨pr, hpr, he⟩ := v.run.chain_some 0 (by decide) r₀ r₁ hr₀ hr₁ p _ hb
    have hpr' : pr = handed.first.p := by
      funext s
      have he' := absExact (he s).1
      rw [hB] at he'
      simp only [b0_norm] at he'
      change pr s = ∑ x : Fin S, handed.first.p x * handed.first.p s at he'
      rwa [← Finset.sum_mul, D0_sum, one_mul] at he'
    exact belief_constant_lik r₁ l₁ hb₁ hl₁ hp₁ p _ (hpr'.symm ▸ hpr)
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((v.run.smoothed_iff 1).mpr (le_of_eq stop0_val.symm))
  have hsm := absExact (v.run.smoothed_stop r₁ q (stop0_val.symm ▸ hr₁) (stop0_val.symm ▸ hq) s)
  have he := absExact (hs₁.estimate s)
  rw [TrialRecord.smoothedAt, hq]
  change q s = _
  rw [hsm, he]
  simp only [StepRecord.beliefMass, hpost, ← Finset.sum_mul, distTotal hs₁.posterior.posterior_dist, one_mul]

theorem successor_outside_A (s : Fin S) (i : Fin E) :
    successorState.1.1.a false s i = 1 + (if i = answerCell then 1 else 0) * handed.first.p s := by
  have h := (record_valid outside0).upper.learn_a false s i
  have hv₀ : upper0.vec 0 false i = 0 := upper0.absent_vec 0 ((outside0_match 0).trans rfl) i
  have hv₁ : upper0.vec 1 false i = (numberedAnswer answer.answer).vec i := by
    change optionalOutsideVector (upper0.outside 1) i = _
    rw [outside0_match]
    rfl
  change successorState.1.1.a false s i = 1 * 1 + 1 * ∑ t : Fin 2, upper0.aTerm t false s i at h
  rw [h, Fin.sum_univ_two]
  simp [Record.aTerm, hv₀, hv₁, numbered_at, head_terminal_smoothed]

theorem successor_outside_likelihood (s : Fin S) (i : Fin E) :
    successorState.1.1.likelihood.A false s i =
      (1 + (if i = answerCell then 1 else 0) * handed.first.p s) / (2 + handed.first.p s) := by
  have hsum : successorState.1.1.aTotal false s = 2 + handed.first.p s := by
    change (∑ i : Fin E, successorState.1.1.a false s i) = _
    simp only [successor_outside_A, Finset.sum_add_distrib, ← Finset.sum_mul]
    have h₁ : (∑ _ : Fin E, (1 : ℝ)) = 2 := by
      simp only [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin E) = 2 by decide, nsmul_eq_mul]
      norm_num
    rw [h₁, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), one_mul]
  change successorState.1.1.a false s i / successorState.1.1.aTotal false s = _
  rw [successor_outside_A, hsum]

local instance : ∀ m, Nonempty (Outcomes L E m)
  | true => inferInstanceAs (Nonempty (Fin L))
  | false => inferInstanceAs (Nonempty (Fin E))
local instance : NeZero A := ⟨by decide⟩

/-- The next forecast is a new computation from the learned likelihood and
the carried upper prior. In particular this is not run zero's `forecast`. -/
def forecast1 (o : Joint L E) : ℝ := ∑ s, successorTrial.gen.model.A s o * handed.first.p s

private theorem forecast1_nonneg (o : Joint L E) : 0 ≤ forecast1 o :=
  Finset.sum_nonneg fun s _ => mul_nonneg (successorTrial.gen.model.A_nonneg s o) (handed.first.nonneg s)

private theorem forecast1_sum : ∑ o, forecast1 o = 1 := by
  unfold forecast1
  rw [Finset.sum_comm]
  simpa only [← Finset.sum_mul, successorTrial.gen.model.A_colsum, one_mul] using D0_sum

def hand1 (c : LifecycleCountSliceGeneral.SliceTables) :=
  Join.hand J forecast1 forecast1_nonneg forecast1_sum (cfg.wrapped.prior c)

def lowerState1 : ℕ → LowerSeed
  | 0 => lowerState 2
  | t + 1 =>
    let c := lowerState1 t
    let r := lowerClick c.val (hand1 c.val).dropOutside ⟨_, c.property⟩
    ⟨r.after .one 1 zero_le_one, r.after_habit_pos .one 1 zero_le_one _ c.property⟩

def lowerRun1 (t : ℕ) : LifecycleClickLevel.ClickRun (lowerState1 t).val β (hand1 (lowerState1 t).val).dropOutside :=
  lowerClick _ _ ⟨_, (lowerState1 t).property⟩

def lowerRecord1 (t : ℕ) : LifecycleClickLevel.ClickRecLevel.Rec :=
  (lowerRun1 t).record .one 1 zero_le_one

private def wrapped1 (t : ℕ) : cfg.wrapped.Run (lowerState1 t).val (hand1 (lowerState1 t).val) :=
  (lowerRun1 t, none)

private def passed1 (t : ℕ) := cfg.wrapped.estimate (wrapped1 t)

local notation "κ₁" => Join.kernel J successorTrial.gen.model.A
local notation "hκ₁" => Join.kernel_nonneg J successorTrial.gen.model.A successorTrial.gen.model.A_nonneg
local notation "ξ₁" => fun t => Join.up J (passed1 t)

private theorem kernel1_pos (s : Fin S) (w : Tagged L E) : 0 < κ₁ s w := by
  change 0 < marginal (successorTrial.gen.model.A s) w.1 w.2
  rw [show marginal (successorTrial.gen.model.A s) w.1 w.2 = successorState.1.1.likelihood.A w.1 s w.2 from
    Modal.marginal_joint successorState.1.1.likelihood s w.1 w.2]
  exact div_pos (successorState.1.1.a_pos _ _ _) (successorState.1.1.aTotal_pos _ _)

private theorem live1 (p : Policy (Fin A) 1) (t : ℕ) :
    (successorTrial.softBeliefUnder κ₁ hκ₁ ξ₁ p t).isSome :=
  successorTrial.softBeliefUnder_isSome_of_pos _ _ _ kernel1_pos p t

private theorem finiteG1 (p : Policy (Fin A) 1) :
    successorTrial.gFrom (successorTrial.softBeliefUnder κ₁ hκ₁ ξ₁) p 0 ≠ ⊤ := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live1 p 0)
  have hC (t : ℕ) (o : Joint L E) : 0 < successorTrial.gen.C.mass t o := by
    change 0 < ∏ m, successorState.1.1.preference m (o m)
    exact Finset.prod_pos fun m _ => successorState.1.1.preference_pos m (o m)
  unfold Trial.gFrom
  simp only [hb, dif_pos Nat.one_pos, expectedFreeEnergy, PolicyHorizon.horizonEFE_one]
  unfold stepTerm stepRisk
  rw [if_neg (fun ⟨o, _, ho⟩ => (ne_of_gt (hC _ _)) (by simpa [Preference.shift] using ho))]
  simp only [← EReal.coe_add, ← EReal.coe_sub]
  exact EReal.coe_ne_top _

private theorem turnExists1 : ∃ z, successorTrial.SoftYields κ₁ hκ₁ ξ₁ 0 Nat.one_pos z := by
  apply successorTrial.exists_softYields _ _ _ _ _ (fun p => successorTrial.softFreeEnergy_ne_bot _ _ _ p 0)
  let p : Policy (Fin A) 1 := fun _ => 0
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live1 p 0)
  exact ⟨p, one_pos, successorTrial.softFreeEnergy_ne_top_of_some _ _ _ p 0 hb, finiteG1 p⟩

private def halt1 : successorTrial.Stopped κ₁ hκ₁ ξ₁ cfg.test where
  stop := 1
  stop_le := le_rfl
  turn := fun _ _ => Classical.choose turnExists1
  stopTemperature := β
  yields := fun t ht => by
    obtain rfl : t = 0 := by omega
    exact Classical.choose_spec turnExists1
  settled := (successorTrial.settledFrom_last_iff _ _ _).2 rfl
  not_before := fun _ _ h => h
  met := fun ht => (Nat.lt_irrefl _ ht).elim

private theorem successor_prediction (turns : Fin 1 → TurnOutput (Fin A))
    (t : ℕ) (ht : t ≤ 1) (s : Fin S) :
    successorTrial.predictedStateAt κ₁ hκ₁ ξ₁ turns t s = handed.first.p s := by
  interval_cases t
  · rfl
  · simp only [Trial.predictedStateAt, dif_pos Nat.one_pos, successor_B, ← Finset.mul_sum]
    trans (∑ p, successorTrial.softPosteriorAt κ₁ hκ₁ ξ₁ (turns 0).temperature 0 p) * handed.first.p s
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live1 p 0)
      simp only [Trial.softMass, hb, b.sum_one, mul_one, Trial.softPosteriorAt]
      rfl
    · suffices ∑ p, successorTrial.softPosteriorAt κ₁ hκ₁ ξ₁ (turns 0).temperature 0 p = 1 by
        rw [this, one_mul]
      unfold Trial.softPosteriorAt Trial.posteriorFrom
      apply PrecisionExists.sum_toReal_posterior _ _ _ _
        (fun p => successorTrial.softFreeEnergy_ne_bot _ _ _ p 0) (fun p => successorTrial.gFrom_ne_bot _ p 0)
      let p : Policy (Fin A) 1 := fun _ => 0
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (live1 p 0)
      exact ⟨p, (PrecisionExists.weightOf_ne_zero_iff _ _ _).2
        ⟨one_ne_zero, successorTrial.softFreeEnergy_ne_top_of_some _ _ _ p 0 hb, finiteG1 p⟩⟩

def stock1 : StockRun cfg successorState handed where
  passedState := passed1
  halt := halt1
  predicted := fun _ => forecast1
  predicted_nonneg := fun _ => forecast1_nonneg
  predicted_sum := fun _ => forecast1_sum
  predicted_eq := fun t ht turns _ o => by
    unfold forecast1 Trial.predictedOutcomeAt
    simp only [successor_prediction turns t ht]
  lowerState := fun t => (lowerState1 t).val
  lowerState_zero := rfl
  run := fun t _ => wrapped1 t
  ascended := fun _ _ => rfl
  carried := fun _ _ => rfl

def run1 : Run cfg successorState handed where
  stock := stock1
  stepOneRecord := fun _ => ⟨lowerRecord1 1, rfl, Subsingleton.elim _ _⟩
  stat := expectedStat stock1
  stat_eq := rfl

private theorem habitPositive : HasHabit (K := cfg) := ⟨fun _ => 0, one_pos⟩
private theorem ok0 : ActiveLowerOk (run outside0) := fun t _ => ⟨_, (lowerState t).property⟩
private theorem ok1 : ActiveLowerOk run1 := fun t _ => ⟨_, (lowerState1 t).property⟩

abbrev upper1 : LifecycleRecord I := assemble run1 (whole I) (upperPol I) habitPositive ok1

theorem record1_valid : upper1.Valid := by
  apply assemble_valid
  intro _ _ h
  cases h

theorem record1_records : upper1.Records run1 :=
  assemble_records run1 (whole I) (upperPol I) habitPositive ok1

theorem record1_lower (t : Fin 2) : upper1.lower t = some (lowerRecord1 t.val) := by
  have ht : t.val ≤ run1.stock.halt.stop := by change t.val ≤ 1; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, observed, _⟩ := record1_records
  obtain ⟨_, _, _, _, q, hq, he⟩ := observed t ht
  change q = lowerRecord1 t.val at he
  rwa [he] at hq

theorem record1_handed (t : Fin 2) :
    upper1.handedFor t = some (fun o => forecast1 (upper1.whole o)) := by
  have ht : t.val ≤ run1.stock.halt.stop := by change t.val ≤ 1; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, observed, _⟩ := record1_records
  exact (observed t ht).2.2.2.1

theorem record1_prior (t : ℕ) : (lowerRecord1 t).dHanded =
    some (hand1 (lowerState1 t).val).dropOutside.first.p := rfl

theorem successor_carries : upper0.Carries upper1 :=
  assemble_carries (run outside0) (whole I) (upperPol I) habitPositive ok0 run1 ok1 rfl

theorem numeric_stack : ValidStackWithin 0 [upper0, upper1] := by
  apply (validStack_iff_validStackWithin_zero _).mp
  refine ⟨?_, .cons_cons successor_carries (.singleton _)⟩
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact record_valid outside0
  · exact record1_valid

/-- Both runs satisfy the exact numeric stack and the answered head has all
five contracts. This checkpoint does not claim a typed successor. -/
theorem answered_head_and_numeric_successor :
    ValidStackWithin 0 [upper0, upper1] ∧ DeclaredTol epsilonMax 0 ∧
    CertifiedEnactment upper0 ∧ Nonempty (TypedStepsRec field 0 upper0 trial0) ∧
    (∃ u, Nonempty (ExecutionRec setup (trial0 1 active1) 0 upper0 (lowerRecord 1) u)) ∧
    AnswerRuleOkRec retained0 0 ∧ PublishedOkRec published0 0 :=
  ⟨numeric_stack, declaredTol_zero, answered_head_joint.2⟩

theorem forecast1_marginal (m : Bool) (o : Outcomes L E m) :
    marginal forecast1 m o = ∑ s, successorState.1.1.likelihood.A m s o * handed.first.p s := by
  unfold marginal forecast1
  calc
    (∑ j : Joint L E, if j m = o then ∑ s, successorTrial.gen.model.A s j * handed.first.p s else 0) =
        ∑ j : Joint L E, ∑ s, (if j m = o then successorTrial.gen.model.A s j else 0) * handed.first.p s := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    _ = ∑ s, marginal (successorTrial.gen.model.A s) m o * handed.first.p s := by
      rw [Finset.sum_comm]
      simp only [marginal, Finset.sum_mul]
    _ = _ := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show marginal (successorTrial.gen.model.A s) m o = successorState.1.1.likelihood.A m s o from
        Modal.marginal_joint successorState.1.1.likelihood s m o]

theorem successor_answer_forecast : marginal forecast1 false answerCell = 61/99 := by
  rw [forecast1_marginal]
  simp only [successor_outside_likelihood, if_true, one_mul]
  let es : Fin S ≃ UpperState I := (Fintype.equivFin _).symm
  let d (u : UpperState I) : ℝ := if u.2 0 = .holds then 3/4 else 1/4
  change (∑ s, ((1 + d (es s)) / (2 + d (es s))) * d (es s)) = _
  rw [es.sum_comp (fun u => ((1 + d u) / (2 + d u)) * d u)]
  have hu : (Finset.univ : Finset (UpperState I)) =
      {(0, fun _ => .holds), (0, fun _ => .fails)} := by decide
  norm_num [hu, d, Finset.sum_insert, Finset.sum_singleton,
    show ClaimTruth.fails ≠ ClaimTruth.holds from by decide,
    show (fun _ : I => ClaimTruth.holds) ≠ (fun _ => .fails) from by decide]

theorem seed_answer_forecast : marginal forecast false answerCell = 1/2 := by
  change marginal (LifecycleJointFixture.X.gen.model.A 0) false answerCell = _
  rw [show marginal (LifecycleJointFixture.X.gen.model.A 0) false answerCell =
    ac.likelihood.A false 0 answerCell from Modal.marginal_joint ac.likelihood _ _ _]
  change (1 : ℝ) / (∑ _ : Fin E, (1 : ℝ)) = _
  simp only [Finset.sum_const, Finset.card_univ, show Fintype.card (Fin E) = 2 by decide, nsmul_eq_mul]
  norm_num

theorem forecast_changed : forecast1 ≠ forecast := by
  intro h
  have he := successor_answer_forecast
  rw [h, seed_answer_forecast] at he
  norm_num at he


#print axioms active0
#print axioms active1
#print axioms events0
#print axioms outside0_match
#print axioms issues_slot_zero
#print axioms slot_one_consumes_prior
#print axioms slot_one_issues_new
#print axioms request_keys_distinct
#print axioms firstStepOk
#print axioms secondStepOk
#print axioms run0_fold
#print axioms run0_projection
#print axioms run0_history
#print axioms run0_answer
#print axioms run0_link
#print axioms publication_reads
#print axioms run0_published
#print axioms run0_execution
#print axioms answered_head_joint
#print axioms successor_raw_tables
#print axioms successor_B_reads_after
#print axioms successor_fixed_DE
#print axioms numbered_at
#print axioms successor_outside_counts
#print axioms successor_outside_preference
#print axioms raw0_constant
#print axioms raw0_pos
#print axioms recorded_lik0
#print axioms D0_sum
#print axioms b0_norm
#print axioms D0_initial
#print axioms upper0_pair
#print axioms successor_raw_B
#print axioms successor_B
#print axioms stop0_val
#print axioms upper_steps
#print axioms receipt0_data
#print axioms absExact
#print axioms distTotal
#print axioms belief_constant_lik
#print axioms head_terminal_smoothed
#print axioms successor_outside_A
#print axioms successor_outside_likelihood
#print axioms forecast1_nonneg
#print axioms forecast1_sum
#print axioms kernel1_pos
#print axioms live1
#print axioms finiteG1
#print axioms turnExists1
#print axioms successor_prediction
#print axioms habitPositive
#print axioms ok0
#print axioms ok1
#print axioms record1_valid
#print axioms record1_records
#print axioms record1_lower
#print axioms record1_handed
#print axioms record1_prior
#print axioms successor_carries
#print axioms numeric_stack
#print axioms answered_head_and_numeric_successor
#print axioms forecast1_marginal
#print axioms successor_answer_forecast
#print axioms seed_answer_forecast
#print axioms forecast_changed

end
end DarkTower.WarMachine.LifecycleJointFixtureStack
