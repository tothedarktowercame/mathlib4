import DarkTower.WarMachine.LifecycleJointFixtureTyped
import DarkTower.WarMachine.LifecycleUpperPublished

/-! # Prepared two-run lifecycle stack (J3)

The answered head and actual carried successor satisfy the record contracts
jointly at ε = 0. Singleton upper with one policy, one prepared fixture, not
a general existence result. Live count 0 of 1.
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


section ExactClickLearning

open ExactBeliefTrajectory LifecycleClickLevel LifecycleCountSlice LifecycleCountSliceGeneral
  LifecycleCountSliceStart LifecycleCountSliceInstance LifecycleClickModel LifecycleClickModelD
  LifecycleClickTransitions LifecycleTurnModel
open LifecycleProperties (loopReading goodReturnClick goodReturnState goodReturnAction goodReturnRequest)
open LifecycleTurn.Examples (state operatorClick operatorResidual)

/-- With positive state-independent likelihoods and constant transition rows, each
one-step smoother reads the corresponding prior (initial or predicted). -/
private theorem smoothOne {σ ω υ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype ω] [DecidableEq ω] [Fintype υ] (x : Trial σ ω υ 1)
    {Ω : Type} [Fintype Ω] (K : σ → Ω → ℝ) (ξ : ℕ → Ω → ℝ)
    (d : σ → ℝ) (hd : ∑ s, d s = 1)
    (hB : ∀ u s s', x.gen.model.B u s s' = d s')
    (l₀ l₁ : ℝ) (hp₀ : 0 < l₀) (hp₁ : 0 < l₁)
    (h₀ : ∀ s, Trial.streamLikelihood K ξ s 0 = l₀)
    (h₁ : ∀ s, Trial.streamLikelihood K ξ s 1 = l₁)
    (p : Policy υ 1) (s : σ) :
    x.softSmoothedMassUpTo K ξ 1 p 0 s = x.gen.model.q₀ s ∧
    x.softSmoothedMassUpTo K ξ 1 p 1 s = d s := by
  have hn : Smoothing.evidence (Trial.streamLikelihood K ξ)
      (fun t => x.gen.model.B (x.actionAt p t)) x.gen.model.q₀ id 1 = l₁ * l₀ := by
    simp only [Smoothing.evidence, Smoothing.fwd, id_eq, h₀, h₁, hB]
    simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum, hd, x.gen.model.q₀_sum, mul_one]
  constructor
  · simp only [Trial.softSmoothedMassUpTo, show 0 + (1 - 0 : ℕ) = 1 by decide, hn,
      if_neg (mul_ne_zero hp₁.ne' hp₀.ne'), Smoothing.smoothed, Smoothing.fwd,
      show (1 - 0 : ℕ) = 1 by decide, Smoothing.bwd, id_eq, h₀, h₁,
      hB, mul_one, ← Finset.sum_mul, hd, one_mul]
    field_simp [hp₀.ne', hp₁.ne']
  · simp only [Trial.softSmoothedMassUpTo, show 1 + (1 - 1 : ℕ) = 1 by decide, hn,
      if_neg (mul_ne_zero hp₁.ne' hp₀.ne'), show (1 - 1 : ℕ) = 0 by decide,
      Smoothing.smoothed, Smoothing.fwd, Smoothing.bwd, id_eq, h₀, h₁,
      hB, mul_one, ← mul_assoc, ← Finset.mul_sum, x.gen.model.q₀_sum]
    field_simp [hp₀.ne', hp₁.ne']

private def aCounts (n : ℕ) (o : Fin ObservationN) : ℚ :=
  1 + if o = lowCell then (n : ℚ) / 4 else 0

private def uniform4 : Fin StateN → ℝ := fun _ => 1/4
private theorem scard : Fintype.card (Fin StateN) = 4 := by decide
private theorem ocard : Fintype.card (Fin ObservationN) = 12 := by decide
private theorem uniformTotal : ∑ s, uniform4 s = 1 := by
  simp only [uniform4, Finset.sum_const, Finset.card_univ, scard, nsmul_eq_mul]; norm_num

private def Invariant (c : SliceTables) (n : ℕ) : Prop :=
  (∀ s o, c.a.conc o s = (aCounts n o : ℝ)) ∧ (∀ u s s', c.b u s s' = c.b u s 0)

private theorem invStart : Invariant lowerStart 0 := by
  constructor
  · intro s o
    change LifecycleCountSlice.aCount lowerCounts _ _ = _
    unfold LifecycleCountSlice.aCount
    split <;> simp [lowerCounts, aCounts]
  · intros
    change LifecycleCountSlice.bCount lowerCounts _ _ _ = LifecycleCountSlice.bCount lowerCounts _ _ _
    simp [LifecycleCountSlice.bCount, lowerCounts]

section Click
variable {c : SliceTables} {h : HandedDown (Fin StateN)} (r : ClickRun c β h)
local notation "XX" => c.trialOf β Nat.one_pos (some h)
local notation "vv" => PointReceipts.vector (startReceipts r.cell)
local notation "RR" => r.record ForgetRates.one 1 zero_le_one

private theorem bUniform {n : ℕ} (hc : Invariant c n) (u s s' : _) :
    (XX).gen.model.B u s s' = uniform4 s' := by
  change c.model.B u s s' = _
  rw [Concentrations.model_B]
  simp only [hc.2, uniform4, Finset.sum_const, Finset.card_univ, scard, nsmul_eq_mul]
  push_cast
  field_simp [(c.b_pos u s 0).ne']

private def aq (n : ℕ) (o : Fin ObservationN) : ℚ := aCounts n o / ∑ i, aCounts n i

private theorem aCast {n : ℕ} (hc : Invariant c n) (s o : _) :
    (aq n o : ℝ) = (XX).gen.model.A s o := by
  change _ = c.model.A s o
  rw [Concentrations.model_A]
  simp [aq, hc.1]

private theorem clickSmooth {n : ℕ} (hc : Invariant c n) (p : Policy (Fin ActionN) 1) (s : Fin StateN) :
    (XX).softSmoothedMassUpTo (XX).gen.model.A vv 1 p 0 s = h.first.p s ∧
    (XX).softSmoothedMassUpTo (XX).gen.model.A vv 1 p 1 s = uniform4 s := by
  have h0 (z : Fin StateN) : Trial.streamLikelihood (XX).gen.model.A vv z 0 = 1 := by
    simp [Trial.streamLikelihood, softLikelihood, PointReceipts.vector, startReceipts]
  have h1 (z : Fin StateN) : Trial.streamLikelihood (XX).gen.model.A vv z 1 = (aq n r.cell : ℝ) := by
    rw [aCast (h := h) hc z, Trial.streamLikelihood,
      PointReceipts.vector_some _ (show startReceipts r.cell 1 = some r.cell from rfl)]
    exact softLikelihood_point _ _ _
  exact smoothOne (XX) _ _ uniform4 uniformTotal (bUniform (h := h) hc) 1 (aq n r.cell)
    one_pos (by rw [aCast (h := h) hc 0 r.cell]; exact c.trial_A_pos β Nat.one_pos _ _) h0 h1 p s

private theorem clickPostTotal (he : ∃ p, 0 < c.e.weight p) :
    ∑ p, (XX).softPosteriorAt (XX).gen.model.A (XX).gen.model.A_nonneg vv β 1 p = 1 := by
  rw [← policyEquiv.sum_comp]
  exact c.sum_softPosterior_stop β Nat.one_pos policyEquiv r.stopped vv r.out (r.softLive he)

private theorem clickInitial {n : ℕ} (hc : Invariant c n) (he : ∃ p, 0 < c.e.weight p) (s : Fin StateN) :
    r.estimate s = h.first.p s := by
  change (XX).softStateEstimateUpTo (XX).gen.model.A (XX).gen.model.A_nonneg vv β 1 0 s = _
  simp only [Trial.softStateEstimateUpTo, (clickSmooth r hc _ s).1,
    ← Finset.sum_mul, clickPostTotal r he, one_mul]

private theorem clickTerminal {n : ℕ} (hc : Invariant c n) (he : ∃ p, 0 < c.e.weight p) (s : Fin StateN) :
    c.softRunEstimate β Nat.one_pos r.stopped 1 s = uniform4 s := by
  change (XX).softStateEstimateUpTo (XX).gen.model.A (XX).gen.model.A_nonneg vv β 1 1 s = _
  simp only [Trial.softStateEstimateUpTo, (clickSmooth r hc _ s).2,
    ← Finset.sum_mul, clickPostTotal r he, one_mul]

private theorem invAfter {n : ℕ} (hc : Invariant c n) (he : ∃ p, 0 < c.e.weight p)
    (hcell : r.cell = lowCell) : Invariant (r.after .one 1 zero_le_one) (n+1) := by
  constructor
  · intro s o
    unfold ClickRun.after
    rw [Concentrations.softRunAfter_a]
    change 1 * c.a.conc o s + 1 * ∑ t ∈ Finset.range 2, vv t o *
      c.softRunEstimate β Nat.one_pos r.stopped t s = _
    rw [Finset.sum_range_succ, Finset.sum_range_one, clickTerminal r hc he, hc.1]
    simp only [PointReceipts.vector, startReceipts, hcell, uniform4, aCounts]
    split_ifs <;> push_cast <;> ring
  · intro u s s'
    change 1 * c.b u s s' + 1 * (XX).softTransitionCountUpTo (XX).gen.model.A _ vv β 1 u s s' =
      1 * c.b u s 0 + 1 * (XX).softTransitionCountUpTo (XX).gen.model.A _ vv β 1 u s 0
    simp only [hc.2, Trial.softTransitionCountUpTo, Finset.range_one, Finset.sum_singleton,
      Nat.zero_add, (clickSmooth r hc _ _).2, uniform4]
end Click

private theorem invHead (n : ℕ) : Invariant (lowerState n).val n := by
  induction n with
  | zero => exact invStart
  | succ n ih =>
    exact invAfter (lowerRun n) ih ⟨_, (lowerState n).property⟩ rfl

private theorem invSuccessor (n : ℕ) : Invariant (lowerState1 n).val (2+n) := by
  induction n with
  | zero => exact invHead 2
  | succ n ih =>
    exact invAfter (lowerRun1 n) ih ⟨_, (lowerState1 n).property⟩ rfl

private def obsNum : Fin L ≃ UpperObservation I := (Fintype.equivFin _).symm
private theorem obsUniv : (Finset.univ : Finset (UpperObservation I)) =
    {(0, .holds, true), (0, .holds, false), (0, .fails, true), (0, .fails, false)} := by decide
private theorem sliceUniv : (Finset.univ : Finset SliceState) =
    {(.holds, .probed), (.holds, .notProbed), (.fails, .probed), (.fails, .notProbed)} := by decide

private theorem headInitialSmooth (s : Fin S) : upper0.core.smoothedAt 0 s = handed.first.p s := by
  let x := LifecycleJointFixture.X
  let K := Join.kernel J x.gen.model.A
  let xi t := Join.up J (passed outside0 t)
  let l t := Trial.streamLikelihood K xi 0 t
  have hL (t z) : Trial.streamLikelihood K xi z t = l t := by
    have hk : K z = K 0 := rfl
    change (∏ w, K z w ^ xi t w) = ∏ w, K 0 w ^ xi t w
    rw [hk]
  have hpos (t) : 0 < l t := by
    unfold l Trial.streamLikelihood softLikelihood
    refine Finset.prod_pos fun w _ => Real.rpow_pos_of_pos ?_ _
    change 0 < marginal (x.gen.model.A 0) w.1 w.2
    rw [show x.gen.model.A 0 = ac.likelihood.joint 0 from rfl, Modal.marginal_joint]
    exact div_pos (ac.a_pos _ _ _) (ac.aTotal_pos _ _)
  have hB (u z z') : x.gen.model.B u z z' = handed.first.p z' := b0_norm u z z'
  have hsm (p z) : x.softSmoothedMassUpTo K xi 1 p 0 z = handed.first.p z :=
    (smoothOne x K xi _ D0_sum hB (l 0) (l 1) (hpos 0) (hpos 1) (hL 0) (hL 1) p z).1
  let post := x.softPosteriorAt K (Join.kernel_nonneg J _ x.gen.model.A_nonneg) xi β 1
  have he : upper0.core.smoothed 0 = some (fun y => (∑ p, post p) * handed.first.p y) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, observed, _⟩ := record_records outside0
    rw [(observed 0 (Nat.zero_le _)).1]
    congr 1
    funext y
    change (∑ p, post p * x.softSmoothedMassUpTo K xi 1 p 0 y) = _
    simp only [hsm, Finset.sum_mul]
  have ht := distTotal ((record_valid outside0).upper.run.smoothed_dist 0 _ he)
  have hpost : ∑ p, post p = 1 := by rwa [← Finset.mul_sum, D0_sum, mul_one] at ht
  rw [TrialRecord.smoothedAt, he]
  change (∑ p, post p) * handed.first.p s = _
  rw [hpost, one_mul]

private def linkedVecQ (t : ClaimTruth) : ℝ := if t = .holds then 197131/268324 else 1/4

private theorem headLinkedVec (t : Fin 2) (o : UpperObservation I) :
    upper0.vec t true (obsNum.symm o) = linkedVecQ o.2.1 := by
  have ht : t.val ≤ (run outside0).stock.halt.stop := by change t.val ≤ 1; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, observed, _⟩ := record_records outside0
  have hp : upper0.passed t = some (lowerRun t.val).estimate := (observed t ht).2.1
  unfold Record.vec
  rw [hp]
  change (∑ s : Fin StateN, toLowerState counts (obsNum (obsNum.symm o)) (stateEquiv.symm s) *
    (lowerRun t.val).estimate s) = _
  rw [obsNum.apply_symm_apply, ← stateEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, clickInitial _ (invHead _) ⟨_, (lowerState t.val).property⟩, hand_eq]
  have hb : ((3/4 : ℚ) : ℝ) = predictedHolds linkedForecast := by rw [forecast_holds]; norm_num
  have hn : ∀ i, 0 ≤ linkedForecast i := fun _ => marginal_nonneg (LifecycleJointFixture.X.gen.model.A_nonneg 0) _ _
  have hs : ∑ i, linkedForecast i = 1 := (obsNum.symm.sum_comp (fun i => marginal forecast true i)).trans
    ((marginal_sum forecast true).trans (LifecycleJointFixture.X.gen.model.A_colsum 0))
  simp_rw [handsDownClaimBelief counts linkedForecast (3/4) hn hs hb]
  rcases o with ⟨i,t',f⟩
  simp only [sliceUniv, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, reduceCtorEq, false_and, and_false, or_false,
    not_false_eq_true]
  cases t' <;> norm_num [toLowerState, linkedVecQ, counts, LifecycleTurnModel.initial,
    show Probe.probed ≠ Probe.notProbed from by decide,
    show ClaimTruth.holds ≠ ClaimTruth.fails from by decide,
    show ClaimTruth.fails ≠ ClaimTruth.holds from by decide]

private def linkedRaw (d : ℝ) (t : ClaimTruth) : ℝ :=
  (9/10) * (if t = .holds then 3 else 1) + 2 * linkedVecQ t * d

private theorem learnedLinkedRaw (s : Fin S) (o : UpperObservation I) :
    successorState.1.1.a true s (obsNum.symm o) = linkedRaw (handed.first.p s) o.2.1 := by
  have hl := (record_valid outside0).upper.learn_a true s (obsNum.symm o)
  rw [← successor_raw_tables.1] at hl
  change _ = (9/10) * (if (obsNum (obsNum.symm o)).2.1 = .holds then 3 else 1) +
    1 * ∑ t : Fin 2, upper0.aTerm t true s (obsNum.symm o) at hl
  rw [hl, obsNum.apply_symm_apply, Fin.sum_univ_two]
  simp only [Record.aTerm, headLinkedVec, headInitialSmooth, head_terminal_smoothed, linkedRaw]
  ring

def linkedForecast1 (o : UpperObservation I) : ℝ := marginal forecast1 true (obsNum.symm o)

theorem successor_linked_holds : predictedHolds linkedForecast1 = 9337251676391/12465724171588 := by
  have htotal (s : Fin S) : successorState.1.1.aTotal true s =
      2 * (linkedRaw (handed.first.p s) .holds + linkedRaw (handed.first.p s) .fails) := by
    change (∑ o : Fin L, successorState.1.1.a true s o) = _
    rw [← obsNum.symm.sum_comp]
    simp only [learnedLinkedRaw, obsUniv, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, and_false, and_true, Bool.false_eq_true,
      Bool.true_eq_false, reduceCtorEq, or_false, not_false_eq_true]
    ring
  have he (o : UpperObservation I) : linkedForecast1 o =
      ∑ s, (linkedRaw (handed.first.p s) o.2.1 /
        (2 * (linkedRaw (handed.first.p s) .holds + linkedRaw (handed.first.p s) .fails))) * handed.first.p s := by
    rw [linkedForecast1, forecast1_marginal]
    refine Finset.sum_congr rfl fun s _ => ?_
    change successorState.1.1.a true s (obsNum.symm o) / successorState.1.1.aTotal true s * _ = _
    rw [learnedLinkedRaw, htotal]
  have hh : linkedForecast1 (0, .holds, false) = linkedForecast1 (0, .holds, true) := by rw [he, he]
  simp only [predictedHolds, obsUniv, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, and_false, and_true, Bool.false_eq_true,
    Bool.true_eq_false, reduceCtorEq, or_false, not_false_eq_true, if_true, if_false, add_zero, hh]
  rw [he]
  let es : Fin S ≃ UpperState I := (Fintype.equivFin _).symm
  let d (u : UpperState I) : ℝ := if u.2 0 = .holds then 3/4 else 1/4
  let f (v : ℝ) := (linkedRaw v .holds / (2 * (linkedRaw v .holds + linkedRaw v .fails))) * v
  change (∑ s, f (d (es s))) + (∑ s, f (d (es s))) = _
  rw [es.sum_comp (fun u => f (d u))]
  have hu : (Finset.univ : Finset (UpperState I)) =
      {(0, fun _ => .holds), (0, fun _ => .fails)} := by decide
  norm_num [hu, d, f, linkedRaw, linkedVecQ, Finset.sum_insert, Finset.sum_singleton,
    show ClaimTruth.fails ≠ ClaimTruth.holds from by decide,
    show (fun _ : I => ClaimTruth.holds) ≠ (fun _ => .fails) from by decide]

private theorem hand1_eq (c : SliceTables) (s : SliceState) :
    (hand1 c).dropOutside.first.p (stateEquiv s) = ∑ o, toLowerState counts o s * linkedForecast1 o := by
  let q := cfg.wrapped.prior c
  change (∑ x : Option (Fin E), cfg.link.descend (fun o => marginal forecast1 true o)
    (stateEquiv s) * ∑ z, q.p (z,x)) = _
  rw [← Finset.mul_sum, Finset.sum_comm (s := Finset.univ), ← Fintype.sum_prod_type, q.sum_one, mul_one]
  change (∑ o : Fin L, toLowerState counts (obsNum o) (stateEquiv.symm (stateEquiv s)) *
    marginal forecast1 true o) = _
  rw [stateEquiv.symm_apply_apply]
  have he (o : Fin L) : marginal forecast1 true o = linkedForecast1 (obsNum o) := by simp [linkedForecast1]
  simp_rw [he]
  exact obsNum.sum_comp (fun o => toLowerState counts o s * linkedForecast1 o)

private def beforeQ : ℚ := 2405930625822881/3228622560441292

theorem successor_lower_holds (c : SliceTables) :
    (hand1 c).dropOutside.first.p (stateEquiv (.holds, .notProbed)) +
    (hand1 c).dropOutside.first.p (stateEquiv (.holds, .probed)) = (beforeQ : ℝ) := by
  rw [hand1_eq, hand1_eq]
  have hb : ((9337251676391/12465724171588 : ℚ) : ℝ) = predictedHolds linkedForecast1 := by
    rw [successor_linked_holds]; norm_num
  have hn : ∀ i, 0 ≤ linkedForecast1 i := fun _ => marginal_nonneg forecast1_nonneg _ _
  have hs : ∑ i, linkedForecast1 i = 1 := (obsNum.symm.sum_comp (fun i => marginal forecast1 true i)).trans
    ((marginal_sum forecast1 true).trans forecast1_sum)
  rw [handsDownClaimBelief counts linkedForecast1 _ hn hs hb, handsDownClaimBelief counts linkedForecast1 _ hn hs hb]
  norm_num [beforeQ, counts, LifecycleTurnModel.initial]

abbrev h₁ (t : ℕ) := (hand1 (lowerState1 t).val).dropOutside
abbrev X₁ (t : ℕ) : ClickTrial := (lowerState1 t).val.trialOf β Nat.one_pos (some (h₁ t))
def incoming1 (t : ℕ) : Belief SliceState where
  p := fun s => (h₁ t).first.p (stateEquiv s)
  nonneg := fun s => (h₁ t).first.nonneg (stateEquiv s)
  sum_one := (stateEquiv.sum_comp _).trans (h₁ t).first.sum_one

private theorem v (t : ℕ) : (lowerRecord1 t).Valid 0 :=
  (lowerRun1 t).record_valid .one 1 zero_le_one ⟨_, (lowerState1 t).property⟩

private theorem step_exists (t : ℕ) (j : Fin 2) : ∃ s, (lowerRecord1 t).step j = some s := by
  apply Option.isSome_iff_exists.mp
  apply ((v t).step_iff j).mpr
  change j ≤ (1 : Fin 2)
  exact Fin.le_def.mpr (by omega)

private def row (t : ℕ) (j : Fin 2) : LowerStep := Classical.choose (step_exists t j)
private theorem row_eq (t : ℕ) (j : Fin 2) : (lowerRecord1 t).step j = some (row t j) :=
  Classical.choose_spec (step_exists t j)

private theorem rcv_zero (t : ℕ) : (lowerRecord1 t).rcv 0 = some .nothing :=
  (lowerRun1 t).record_rcv_zero .one 1 zero_le_one
private theorem rcv_one (t : ℕ) : (lowerRecord1 t).rcv 1 = some (.said lowCell) :=
  (lowerRun1 t).record_rcv_one .one 1 zero_le_one
private theorem beforeV (t : ℕ) : (row t 0).ValidRcv .nothing 0 :=
  (v t).before 0 _ _ (by change (0 : Fin 2) < 1; decide) (row_eq t 0) (rcv_zero t)
private theorem stopV (t : ℕ) : (row t 1).ValidAtStop (.said lowCell) 0 :=
  (v t).atStop _ _ (row_eq t 1) (rcv_one t)

private def ret : Fin PolicyN := policyEquiv.symm LifecycleJointFixture.returnPolicy
private def aRet : Fin ActionN := actionEquiv .returnToOperator

private theorem rowPrior (t : ℕ) (p : Fin PolicyN) :
    (row t 0).priorUnder p = some (h₁ t).first.p := by
  have hi : (row t 0).step.val = 0 := congrArg Fin.val ((v t).index 0 _ (row_eq t 0))
  have hb := ((row t 0).beliefValidRcv_nothing 0).mp (beforeV t).belief
  exact (hb.first hi p).1.trans (congrArg some (((v t).handed_D _ (record1_prior t)).2 _ _ (row_eq t 0)))

private theorem terminalBelief (t : ℕ)
    (hB : ∀ u s s', (X₁ t).gen.model.B u s s' = 1/4)
    (z : ℝ) (hz : 0 < z) (hA : ∀ s, (X₁ t).gen.model.A s lowCell = z)
    (p : Fin PolicyN) : (row t 1).belief p = some uniform4 := by
  let r₀ := row t 0
  let r₁ := row t 1
  let d := (h₁ t).first.p
  have hb0 : r₀.belief p = some d := by
    rw [((r₀.beliefValidRcv_nothing 0).mp (beforeV t).belief).belief_eq]
    exact rowPrior t p
  have hbr := (steps (lowerRun1 t) 0 (row_eq t 0)).2.1
  obtain ⟨pr, hpr, he⟩ := (v t).chain_some 0 (by decide) r₀ r₁ (row_eq t 0) (row_eq t 1) p d hb0
  have hu : pr = uniform4 := by
    funext s
    have hh := absExact (he s).1
    rw [hbr] at hh
    simp only [hB, ← Finset.sum_mul, d, (h₁ t).first.sum_one, one_mul] at hh
    exact hh
  subst pr
  have hb : r₁.BeliefValidWith (fun s => r₁.A s lowCell) 0 := (stopV t).belief
  have hAr : r₁.A = (X₁ t).gen.model.A := (steps (lowerRun1 t) 1 (row_eq t 1)).1
  have hEv : StepRecord.evidenceWith (fun s => r₁.A s lowCell) uniform4 = z := by
    simp only [StepRecord.evidenceWith, hAr, hA, uniform4, Finset.sum_const, Finset.card_univ,
      scard, nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.mp ((hb.belief_iff p).mpr
    ⟨uniform4, hpr, hEv.symm ▸ hz⟩)
  have hb'' : b = uniform4 := by
    funext s
    rw [absExact (hb.bayes p _ _ hpr hb' s), hEv, hAr, hA, uniform4]
    field_simp
  exact hb'' ▸ hb'

private theorem allB (t : Fin 2) (u : Fin ActionN) (s s' : Fin StateN) :
    (X₁ t.val).gen.model.B u s s' = 1/4 := bUniform (invSuccessor t.val) u s s'

private theorem aPos (t : Fin 2) : 0 < (aq (2+t.val) lowCell : ℝ) := by
  rw [aCast (h := h₁ t.val) (invSuccessor t.val) (0 : Fin StateN)]
  exact (lowerState1 t.val).val.trial_A_pos β Nat.one_pos _ _

private theorem bothBeliefs (t : Fin 2) (p : Fin PolicyN) : (row t.val 1).belief p = some uniform4 :=
  terminalBelief t.val (allB t) (aq (2+t.val) lowCell) (aPos t)
    (fun s => (aCast (h := h₁ t.val) (invSuccessor t.val) s lowCell).symm) p

private theorem posterior_zero {r : LowerStep} {p : Fin PolicyN}
    (h : r.PosteriorValid 0) (he : (r.E p).value = 0) : r.posterior p = 0 := by
  apply h.posterior_none
  cases hlog : r.logPosterior p with
  | none => rfl
  | some l =>
    have H := (h.logPosterior_iff p).mp (by simp [hlog])
    exact ((not_lt_of_ge he.le) H.2).elim

private theorem sparseAfter {c : SliceTables} {h : HandedDown (Fin StateN)} (r : ClickRun c β h)
    (he : ∃ p, 0 < c.e.weight p) (p : Fin PolicyN) (hp : c.e.weight (policyEquiv p) = 0) :
    (r.after .one 1 zero_le_one).e.weight (policyEquiv p) = 0 := by
  let rr := r.record .one 1 zero_le_one
  have hv := r.record_valid .one 1 zero_le_one he
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((hv.step_iff 1).mpr le_rfl)
  have hs := hv.atStop z _ hz (r.record_rcv_one .one 1 zero_le_one)
  have hz0 := posterior_zero hs.posterior ((steps r 1 hz).2.2.2.2.1 p |>.trans hp)
  have hl := absExact (hv.learn_e z hz p)
  change (r.after .one 1 zero_le_one).e.weight (policyEquiv p) = 1 * c.e.weight (policyEquiv p) +
    1 * z.posterior p at hl
  rw [hl, hp, hz0]; norm_num

private theorem sparseHead (n : ℕ) (p : Fin PolicyN) (hp : p ≠ ret) :
    (lowerState n).val.e.weight (policyEquiv p) = 0 := by
  induction n with
  | zero =>
    have h : policyEquiv p ≠ LifecycleJointFixture.returnPolicy := by
      intro he; exact hp (policyEquiv.injective (he.trans (policyEquiv.apply_symm_apply _).symm))
    simp [lowerState, lowerStart, h]
  | succ n ih => exact sparseAfter (lowerRun n) ⟨_, (lowerState n).property⟩ p ih

private theorem sparse (t : ℕ) (p : Fin PolicyN) (hp : p ≠ ret) :
    (lowerRecord1 t).eBefore p = 0 := by
  change (lowerState1 t).val.e.weight (policyEquiv p) = 0
  induction t with
  | zero => exact sparseHead 2 p hp
  | succ n ih => exact sparseAfter (lowerRun1 n) ⟨_, (lowerState1 n).property⟩ p ih

private theorem mass (t : Fin 2) (ht : (row t.val 0).step.val < 1) (u : Fin ActionN) :
    (row t.val 0).actionMass ht u = if u = aRet then 1 else 0 := by
  have hs := distTotal (beforeV t.val).posterior.posterior_dist
  have hp0 (p : Fin PolicyN) (hp : p ≠ ret) : (row t.val 0).posterior p = 0 :=
    posterior_zero (beforeV t.val).posterior (((v t.val).model_E 0 _ (row_eq t.val 0) p).trans (sparse t.val p hp))
  have hret : (row t.val 0).posterior ret = 1 := by
    rw [← hs]
    exact (Finset.sum_eq_single ret (fun _ _ => hp0 _) (by simp)).symm
  unfold StepRecord.actionMass
  rw [Finset.sum_eq_single ret]
  · rw [hret, (steps (lowerRun1 t.val) 0 (row_eq t.val 0)).2.2.2.2.2]
    unfold ret
    rw [policyEquiv.apply_symm_apply]
    change (if aRet = u then (1 : ℝ) else 0) = _
    by_cases h : u = aRet <;> simp [h, eq_comm (a := aRet)]
  · intro p _ hp
    rw [hp0 p hp]
    split <;> rfl
  · simp

private theorem ret_action (t : Fin 2) : (row t.val 0).action = some aRet := by
  have hi : (row t.val 0).step.val < 1 := by rw [(v t.val).index 0 _ (row_eq t.val 0)]; decide
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((beforeV t.val).action.action_iff.mpr hi)
  have hh := (beforeV t.val).action.most hi a ha aRet
  rw [mass, mass, if_pos rfl, add_zero] at hh
  split_ifs at hh with he
  · exact he ▸ ha
  · norm_num at hh

private def afterQ (_ : Fin 2) : ℚ := 1/2

def facts (t : Fin 2) : LifecycleClickFacts :=
  let before := { goodReturnState with claimBelief := (state beforeQ 10).claimBelief }
  let after := { goodReturnState with claimBelief := (state (afterQ t) 10).claimBelief }
  { goodReturnClick with
    before := before
    after := after
    outcome := .operatorReturn "r" goodReturnRequest after }

def clickRecord (t : Fin 2) : ClickRecord where
  facts := facts t
  step := 1
  policy := ret
  stateIndex := id
  actionIndex := id
  observationIndex := id
  policyOf := policyEquiv
  trialRecord := lowerRecord1 t.val

def clickModel (t : ℕ) : ClickModel where
  A := fun s o => (X₁ t).gen.model.A (stateEquiv s) (observationEquiv o)
  A_nonneg := fun _ _ => (X₁ t).gen.model.A_nonneg _ _
  A_rowsum := fun s => (observationEquiv.sum_comp _).trans ((X₁ t).gen.model.A_colsum (stateEquiv s))
  B := fun u s s' => (X₁ t).gen.model.B (actionEquiv u) (stateEquiv s) (stateEquiv s')
  B_nonneg := fun _ _ _ => (X₁ t).gen.model.B_nonneg _ _ _
  B_rowsum := fun u s => (stateEquiv.sum_comp _).trans ((X₁ t).gen.model.B_rowsum (actionEquiv u) (stateEquiv s))

private theorem tables (t : Fin 2) : RationalDecisionTables (clickRecord t) := by
  refine ⟨fun _ o => aq (2+t.val) o, fun _ _ _ => 1/4, ?_⟩
  intro j r hr
  have h := steps (lowerRun1 t.val) j hr
  constructor
  · intro s o
    rw [h.1]
    exact aCast (h := h₁ t.val) (invSuccessor t.val) s o
  · intro u s s'
    rw [h.2.1, allB t]
    norm_num

private theorem priorMarg (t : Fin 2) : holdsMass (incoming1 t.val).p = beforeQ := by
  change (h₁ t.val).first.p (stateEquiv (.holds, .probed)) +
    (h₁ t.val).first.p (stateEquiv (.holds, .notProbed)) = (beforeQ : ℝ)
  rw [add_comm, successor_lower_holds]

private abbrev StateOf (t : ClaimTruth) (p : Probe) := stateEquiv (t, p)
private abbrev ObservationOf (v : Option ObservationValue) (c : CostBucket) := observationEquiv (v, c)

private theorem correspondence (t : Fin 2) :
    ModelCorrespondenceRec StateOf ObservationOf actionEquiv (clickRecord t) (clickModel t.val) := by
  intro j r _ hr
  have h := steps (lowerRun1 t.val) j hr
  constructor
  · intros; rw [h.1]; rfl
  · intros; rw [h.2.1]; rfl

private theorem represents (t : Fin 2) :
    ModelRecordRepresentsTrialWithinD 0 (X₁ t.val) StateOf ObservationOf actionEquiv (clickRecord t) := by
  refine ⟨0, row t.val 0, row t.val 1, rfl, Function.bijective_id, Function.bijective_id,
    Function.bijective_id, policyEquiv.bijective, row_eq _ _, row_eq _ _, rcv_zero _, ?_,
    ret_action t, ?_, ?_, ?_⟩
  · have ho := obs_one (lowerRun1 t.val) (row_eq t.val 1)
    rw [ho]
    exact rcv_one _
  · intro r hr
    have h (j : Fin 2) (hr' : r = row t.val j) := steps (lowerRun1 t.val) j (hr'.symm ▸ row_eq t.val j)
    obtain ⟨hA,hB,hD,hC,hE,hP⟩ := hr.elim (h 0) (h 1)
    refine ⟨fun _ _ => ?_, fun _ _ _ => ?_, fun _ => ?_, fun _ _ => ?_, fun _ => ?_, fun _ _ => ?_⟩
    · simp [clickRecord, hA]
    · simp [clickRecord, hB]
    · simp [clickRecord, hD]
    · simp [clickRecord, hC]
    · simp [clickRecord, hE, Concentrations.trialOf_E]
    · simp [clickRecord, hP]
  · refine ⟨(h₁ t.val).first.p, rowPrior _ _, ?_⟩
    simpa [clickRecord, facts, goodReturnClick, goodReturnAction, StateOf, state,
      LifecycleAction.residual, holdsMass, incoming1] using priorMarg t
  · refine ⟨obs_one (lowerRun1 t.val) (row_eq t.val 1), fun _ => ⟨uniform4, bothBeliefs t ret, ?_⟩⟩
    norm_num [clickRecord, uniform4, facts, goodReturnClick, goodReturnAction,
      LifecycleAction.residual, state, afterQ]

private theorem sliceCard : Fintype.card SliceState = 4 := by decide

private theorem modelUpdate (t : Fin 2) :
    ∃ q, bayesUpdate (forwardModelD (clickModel t.val) (incoming1 t.val))
      ((clickModel t.val).B .returnToOperator) ((clickModel t.val).B_nonneg _)
      (none, .low) (incoming1 t.val) = some q ∧ ∀ s, q.p s = 1/4 := by
  let m := clickModel t.val
  let d := incoming1 t.val
  let f := forwardModelD m d
  let a : ℝ := aq (2+t.val) lowCell
  let o : SliceObservation := (none, .low)
  have hB (s s' : SliceState) : m.B .returnToOperator s s' = 1/4 :=
    allB t _ _ _
  have hA (s : SliceState) : f.A s o = a := (aCast (h := h₁ t.val) (invSuccessor t.val) (stateEquiv s) lowCell).symm
  have hp (s : SliceState) : predictedState (m.B .returnToOperator) d.p s = 1/4 := by
    simp only [predictedState, hB, ← Finset.mul_sum, d.sum_one, mul_one]
  have hZ : observationProbability f.A (m.B .returnToOperator) o d.p = a := by
    simp only [observationProbability, hA, hp, Finset.sum_const, Finset.card_univ, sliceCard, nsmul_eq_mul]
    push_cast
    ring
  have ha : a ≠ 0 := (aPos t).ne'
  have he : exactUpdate f.A (m.B .returnToOperator) o d.p = some (fun _ => 1/4) := by
    unfold exactUpdate
    rw [hZ, if_neg ha]
    congr 1
    funext s
    rw [hA, hp]
    field_simp
  have hb := bayesUpdate_p f (m.B .returnToOperator) (m.B_nonneg _) o d
  rw [exactBeliefUpdate_def, he] at hb
  obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨q, hq, congrFun hq'⟩

private theorem after_bounded (t : Fin 2) : ClaimBeliefsBounded (facts t).after := by
  intro id
  by_cases hn : id = "r" <;> norm_num [facts, state, afterQ, hn]
private theorem before_bounded (t : Fin 2) : ClaimBeliefsBounded (facts t).before := by
  intro id
  by_cases hn : id = "r" <;> norm_num [facts, state, beforeQ, hn]

private theorem adapter (t : Fin 2) : ModelAdapterConsistentD ⟨facts t, clickModel t.val⟩ (incoming1 t.val) := by
  refine ⟨?_, LiveField.Examples.good_accepted, before_bounded t, after_bounded t, ?_, ?_, ?_, ?_⟩
  · exact ⟨LiveField.Examples.pinA, rfl, by simp [MissionReading.FreshFor,
      facts, goodReturnClick, loopReading, LiveField.Examples.pinA]⟩
  · norm_num [StepCostValid, facts, goodReturnClick, operatorClick, LifecycleTurn.Examples.base]
  · simp [BoundaryValid, facts, goodReturnClick, goodReturnAction, operatorClick, LifecycleTurn.Examples.base, goodReturnState]
    exact LegalPhaseMove.stay _
  · change OutcomeObligations (facts t) ∧ ClaimBeliefsBounded (facts t).before ∧
      ClaimBeliefsBounded (facts t).after ∧ ModelClaimBeliefTransitionD ⟨facts t, clickModel t.val⟩ (incoming1 t.val)
    refine ⟨?_, before_bounded t, after_bounded t, ?_⟩
    · simp [OutcomeObligations, facts, goodReturnClick, goodReturnAction, goodReturnRequest,
        goodReturnState, operatorClick, LifecycleTurn.Examples.base, OperatorReturnValid, loopReading, state, operatorResidual]
    · obtain ⟨q, hq, he⟩ := modelUpdate t
      refine ⟨?_, q, hq, ?_, ?_⟩
      · simpa [facts, goodReturnClick, goodReturnAction, LifecycleAction.residual, state] using priorMarg t
      · norm_num [holdsMass, he, facts, goodReturnClick, goodReturnAction,
          LifecycleAction.residual, state, afterQ]
      · intro id h
        have hn : id ≠ "r" := h
        simp [facts, state, hn]
  · simp [RuledClauses, facts, goodReturnClick, goodReturnAction, goodReturnState, operatorClick,
      LifecycleTurn.Examples.base, state, operatorResidual]

private def pointBoxes : ActionBoxes ActionN := by
  let p := fun u => if u = aRet then (1 : ℚ) else 0
  exact ⟨p, p, fun _ => le_rfl, false, by simp⟩
private theorem boxes_valid : pointBoxes.Certified (some aRet) := by
  apply ActionBoxes.Certified.selected rfl
  refine ⟨fun u hu => ?_, fun u hu => ?_⟩
  · simp [pointBoxes, hu]
  · by_contra hn
    have h := hu aRet (Ne.symm hn)
    norm_num [pointBoxes, hn] at h

private theorem certified (t : Fin 2) : CertifiedClick (clickRecord t) pointBoxes := by
  have hi : (row t.val 0).step.val < 1 := by rw [(v t.val).index 0 _ (row_eq t.val 0)]; decide
  refine ⟨⟨row t.val 0, aRet, row_eq _ _, ret_action t, hi, boxes_valid⟩, ?_⟩
  intro r hr ht u
  have he : r = row t.val 0 := Option.some.inj (hr.symm.trans (row_eq t.val 0))
  subst r
  rw [mass]
  by_cases hu : u = aRet <;> simp [pointBoxes, hu]

def typedClick (t : Fin 2) : TypedClickRec (X₁ t.val) 0 where
  record := clickRecord t
  rational := tables t
  step := rfl
  index := rfl
  model := clickModel t.val
  incoming := incoming1 t.val
  handedModel := ⟨_, record1_prior t.val, fun _ => rfl⟩
  adapter := adapter t
  correspondence := correspondence t
  represents := represents t
  valid := v t.val
  cap := declaredTol_zero
  boxes := pointBoxes
  certified := certified t

abbrev trial1 : Trials upper1 := fun t _ => X₁ t.val

theorem successor_active : Active upper1 1 := by
  have hs := record1_records.2.1
  change upper1.core.stop.val = 1 at hs
  change 1 ≤ upper1.core.stop.val
  omega

theorem successor_certified : CertifiedEnactment upper1 := by
  have v := record1_valid
  have hs : (0 : Fin 2) < upper1.core.stop := by
    have h := successor_active
    change 1 ≤ upper1.core.stop.val at h
    exact Fin.lt_def.mpr (by omega)
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp ((v.upper.run.step_iff 0).mpr hs.le)
  obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp ((v.upper.run.rcv_iff 0).mpr hs.le)
  have hi : r.step.val < 1 := by rw [v.upper.run.index 0 r hr]; decide
  have vr := v.upper.run.before 0 r rc hs hr hrc
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (vr.action.action_iff.mpr hi)
  have he : upper1.enacted = some a := (v.upper.b.action r hr).symm.trans ha
  refine ⟨fun _ => ⟨a, boxes, he, ?_, ?_⟩, fun hn => (hn (successor_active)).elim⟩
  · exact .selected rfl ⟨fun u h => (h (Subsingleton.elim u a)).elim,
      fun u _ => Subsingleton.elim u a⟩
  · refine ⟨r, hr, ha, hi, fun u => ?_⟩
    have hpol (p : Fin P) : r.policy p ⟨r.step.val, hi⟩ = u := Subsingleton.elim _ _
    have hmass : r.actionMass hi u = 1 := by
      simpa only [StepRecord.actionMass, hpol, if_true] using
        sub_eq_zero.mp (abs_nonpos_iff.mp vr.posterior.posterior_dist.2)
    simp [boxes, hmass]


def steps1 : TypedStepsRec field 0 upper1 trial1 where
  valid := upper1.valid_iff_validWithin_zero.mp record1_valid
  cap := declaredTol_zero
  click := fun t _ => typedClick t
  stored_lower := fun t _ => record1_lower t
  handed := fun t _ => record1_prior t.val
  chosen := fun ht => by
    obtain ⟨u, bs, he, hc, hen⟩ := successor_certified.1 ht
    exact ⟨u, bs, he, hc, hen, rfl⟩

theorem successor_execution :
    ∃ u, Nonempty (ExecutionRec setup (trial1 1 successor_active) 0 upper1 (lowerRecord1 1) u) :=
  steps1.toExecutionRec setup successor_active

theorem successor_actual_slots (h0 : Active upper1 0) (h1 : Active upper1 1) :
    (steps1.click 0 h0).record.trialRecord = lowerRecord1 0 ∧
    (steps1.click 1 h1).record.trialRecord = lowerRecord1 1 ∧ lowerRecord1 0 ≠ lowerRecord1 1 := by
  refine ⟨rfl, rfl, ?_⟩
  have hc := record1_valid.adjacent _ _ (record1_lower 0) (record1_lower 1)
  intro he
  have hs : (lowerRecord1 0).dAfter = (lowerRecord1 0).dBefore :=
    hc.2.1.1.symm.trans (congrArg TrialRecord.dBefore he).symm
  have hv := v 0
  have ht := distTotal (hv.smoothed_dist 0 (lowerRun1 0).estimate rfl)
  have hz (s : Fin StateN) : (lowerRun1 0).estimate s = 0 := by
    have hl := absExact (hv.learn_d s)
    change (lowerRecord1 0).dAfter s = 1 * (lowerRecord1 0).dBefore s + (lowerRun1 0).estimate s at hl
    rw [hs, one_mul] at hl
    linarith
  simp [hz] at ht

theorem successor_low_likelihoods (s : Fin StateN) :
    (X₁ 0).gen.model.A s lowCell = 3/25 ∧ (X₁ 1).gen.model.A s lowCell = 7/51 := by
  refine ⟨(aCast (h := h₁ 0) (invSuccessor 0) s lowCell).symm.trans ?_,
    (aCast (h := h₁ 1) (invSuccessor 1) s lowCell).symm.trans ?_⟩ <;>
  simp only [aq, aCounts, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    ocard, nsmul_eq_mul, if_true, Finset.sum_ite_eq', Finset.mem_univ] <;> norm_num

/-- Read the actual learned forecast through the numbered hand-down, cell by
cell at the same slots where the before claims are retained. -/
theorem successor_before_from_descent (t : Fin 2) (ht : Active upper1 t) :
    ((steps1.click t ht).record.facts.before.claimBelief
      (steps1.click t ht).record.facts.selectedAction.residual : ℝ) =
      2405930625822881/3228622560441292 := by
  let d := fun o => forecast1 (upper1.whole o)
  have hd : upper1.handedFor t = some d := record1_handed t
  obtain ⟨d', hd', he⟩ := steps1.handed_descent t ht
  have hj : d' = d := Option.some.inj (hd'.symm.trans hd)
  subst d'
  have hex (i : Fin StateN) : (trial1 t ht).gen.model.q₀ i =
      ∑ o, upper1.link.toState (upper1.whole o true) i * d o := absExact (he i)
  have hrows (s : SliceState) :
      (∑ o, upper1.link.toState (upper1.whole o true)
        ((steps1.click t ht).record.stateIndex (stateEquiv s)) * d o) =
      ∑ o, toLowerState counts o s * linkedForecast1 o := by
    change (∑ o, upper1.link.toState (upper1.whole o true) (stateEquiv s) * d o) = _
    rw [← hex (stateEquiv s)]
    exact hand1_eq (lowerState1 t.val).val s
  have hp : ∀ i, 0 ≤ linkedForecast1 i := fun _ => marginal_nonneg forecast1_nonneg _ _
  have hs : ∑ i, linkedForecast1 i = 1 := (obsNum.symm.sum_comp (fun i => marginal forecast1 true i)).trans
    ((marginal_sum forecast1 true).trans forecast1_sum)
  have hb : ((9337251676391/12465724171588 : ℚ) : ℝ) = predictedHolds linkedForecast1 := by
    rw [successor_linked_holds]; norm_num
  rw [steps1.before_of_exact_descent t ht counts linkedForecast1 _ hp hs hb hd hex hrows]
  norm_num [counts]

theorem successor_stored_beliefs (t : Fin 2) (ht : Active upper1 t) :
    let T := steps1.click t ht
    holdsMass T.incoming.p = 2405930625822881/3228622560441292 ∧
    ∃ z, T.record.trialRecord.step 1 = some z ∧
      z.belief T.record.policy = some uniform4 ∧
      T.record.facts.after.claimBelief "r" = 1/2 := by
  refine ⟨?_, row t.val 1, row_eq _ _, bothBeliefs t ret, rfl⟩
  rw [show holdsMass (steps1.click t ht).incoming.p = (beforeQ : ℝ) from priorMarg t]
  norm_num [beforeQ]

end ExactClickLearning

def request10 : PendingRequest := ⟨⟨1, 0, "r"⟩, LifecycleProperties.goodReturnRequest⟩
def request11 : PendingRequest := ⟨⟨1, 1, "r"⟩, LifecycleProperties.goodReturnRequest⟩

def receipts1 (t : Fin 2) (_ : Active upper1 t) : Option (AnswerReceipt I) := none

def retained1 : RetainedRunRec field 0 upper1 trial1 where
  steps := steps1
  receipt := receipts1
  incoming := retained0.final
  final := [request11, request10, request1]

private def event10 : Event I := steps1.event receipts1 0 (Nat.zero_le _)
private def event11 : Event I := steps1.event receipts1 1 successor_active

private theorem events1 : retained1.ledgerRec.events = ⟨event10, some event11⟩ := by
  change steps1.events receipts1 = _
  unfold TypedStepsRec.events
  rw [dif_pos successor_active]
  rfl

theorem successor_outside_absent (t : Fin 2) : upper1.outside t = none := by
  have ht : t.val ≤ run1.stock.halt.stop := by change t.val ≤ 1; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, observed, _⟩ := record1_records
  exact (observed t ht).2.2.1

theorem run1_fold : retained1.ledgerRec.events.fold 1 retained1.incoming = some retained1.final := by
  rw [events1]
  rfl

theorem run1_projection : RunAnswerOk field 1 retained1.ledgerRec upper1.outside := by
  refine ⟨?_, ?_, run1_fold⟩
  · rw [events1, successor_outside_absent]
    exact ⟨rfl, fun _ h => by cases h⟩
  · intro second h
    rw [events1] at h
    obtain rfl := Option.some.inj h.symm
    refine ⟨[request10, request1], ?_, ?_⟩
    · rw [events1]
      rfl
    · rw [successor_outside_absent]
      exact ⟨rfl, fun _ he => by cases he⟩

theorem retained_consecutive : ValidConsecutiveRec retained0 retained1 0 := by
  refine ⟨numeric_stack, ?_⟩
  change LifecycleAnswerRule.ValidStack [retained0.ledgerRec, retained1.ledgerRec]
  exact stack_pair.mpr ⟨rfl, run0_fold, rfl, run1_fold⟩

theorem run1_history : LedgerHistoryRec retained1 1 (retained0.ledgerRec.events.history 0 []) :=
  .next retained0 run0_history retained_consecutive

theorem run1_answer : AnswerRuleOkRec retained1 1 :=
  of_records_rec retained1 1 rfl ⟨_, run1_history⟩ run1_projection

def published1 : PublishedRec field 0 upper1 trial1 := ⟨retained1, publishMap upper1⟩

theorem run1_published : PublishedOkRec published1 1 :=
  ⟨run1_answer, publication_reads retained1⟩

/-- One prepared record satisfies the record contracts jointly; live count 0 of 1.
This is a singleton upper with one policy at ε = 0, not a general existence or
engine-tolerance result. Run 1's retained history extends the actual run 0. -/
theorem lifecycle_joint :
    ValidStackWithin 0 [upper0, upper1] ∧ DeclaredTol epsilonMax 0 ∧
    CertifiedEnactment upper0 ∧ CertifiedEnactment upper1 ∧
    Nonempty (TypedStepsRec field 0 upper0 trial0) ∧ Nonempty (TypedStepsRec field 0 upper1 trial1) ∧
    (∃ u, Nonempty (ExecutionRec setup (trial0 1 active1) 0 upper0 (lowerRecord 1) u)) ∧
    AnswerRuleOkRec retained0 0 ∧ AnswerRuleOkRec retained1 1 ∧
    PublishedOkRec published0 0 ∧ PublishedOkRec published1 1 ∧
    LedgerHistoryRec retained1 1 (retained0.ledgerRec.events.history 0 []) :=
  ⟨numeric_stack, declaredTol_zero, record_certified outside0, successor_certified,
    ⟨steps0⟩, ⟨steps1⟩, run0_execution, run0_answer, run1_answer, run0_published, run1_published,
    run1_history⟩



#print axioms smoothOne
#print axioms scard
#print axioms ocard
#print axioms uniformTotal
#print axioms invStart
#print axioms bUniform
#print axioms aCast
#print axioms clickSmooth
#print axioms clickPostTotal
#print axioms clickInitial
#print axioms clickTerminal
#print axioms invAfter
#print axioms invHead
#print axioms invSuccessor
#print axioms obsUniv
#print axioms sliceUniv
#print axioms headInitialSmooth
#print axioms headLinkedVec
#print axioms learnedLinkedRaw
#print axioms successor_linked_holds
#print axioms hand1_eq
#print axioms successor_lower_holds
#print axioms v
#print axioms step_exists
#print axioms row_eq
#print axioms rcv_zero
#print axioms rcv_one
#print axioms beforeV
#print axioms stopV
#print axioms rowPrior
#print axioms terminalBelief
#print axioms allB
#print axioms aPos
#print axioms bothBeliefs
#print axioms posterior_zero
#print axioms sparseAfter
#print axioms sparseHead
#print axioms sparse
#print axioms mass
#print axioms ret_action
#print axioms tables
#print axioms priorMarg
#print axioms correspondence
#print axioms represents
#print axioms sliceCard
#print axioms modelUpdate
#print axioms after_bounded
#print axioms before_bounded
#print axioms adapter
#print axioms boxes_valid
#print axioms certified
#print axioms successor_active
#print axioms successor_certified
#print axioms successor_execution
#print axioms successor_actual_slots
#print axioms successor_low_likelihoods
#print axioms successor_before_from_descent
#print axioms successor_stored_beliefs
#print axioms events1
#print axioms successor_outside_absent
#print axioms run1_fold
#print axioms run1_projection
#print axioms retained_consecutive
#print axioms run1_history
#print axioms run1_answer
#print axioms run1_published
#print axioms lifecycle_joint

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
