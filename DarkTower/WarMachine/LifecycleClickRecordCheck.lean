import DarkTower.AIF.RationalCheckTrial
import DarkTower.WarMachine.LifecycleClickModel

/-! # Rational correspondence check for lifecycle click records

The expected trial tables are a separate input. The soundness theorem ties them
pointwise to the represented trial; neither the check nor its proof derives the
expected trial from the stored steps. This checks correspondence, not generic
record validity or click conformance.
-/

namespace DarkTower.WarMachine.LifecycleClickRecordCheck

open DarkTower.AIF LifecycleTurn LifecycleTurnModel LifecycleClickModel

/-- Exact rational cells of the independently supplied trial, restricted to the
indices read by `ModelRecordRepresentsTrial`. -/
structure QTrialCells (S O U : Type*) (H : ℕ) where
  A : S → O → ℚ
  B : U → S → S → ℚ
  q₀ : S → ℚ
  C : Fin (H+1) → O → ℚ
  E : Policy U H → ℚ

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] {H nP nS nO nU : ℕ}

/-- The caller proves that the supplied cells are those of the trial it ran. -/
def QTrialCells.Represents (cells : QTrialCells S O U H) (trial : Trial S O U H) : Prop :=
  (∀ s o, (cells.A s o : ℝ) = trial.gen.model.A s o) ∧
  (∀ u s s', (cells.B u s s' : ℝ) = trial.gen.model.B u s s') ∧
  (∀ s, (cells.q₀ s : ℝ) = trial.gen.model.q₀ s) ∧
  (∀ n o, (cells.C n o : ℝ) = trial.gen.C.mass n.val o) ∧
  (∀ p, (cells.E p : ℝ) = trial.gen.E.weight p)

private def QStepCells (cells : QTrialCells S O U H)
    (stateIndex : S → Fin nS) (actionIndex : U → Fin nU) (observationIndex : O → Fin nO)
    (policyOf : Fin nP → Policy U H) (r : QStepRecord nP nS nO nU H) : Prop :=
  (∀ s o, r.A (stateIndex s) (observationIndex o) = cells.A s o) ∧
  (∀ u s s', r.B (actionIndex u) (stateIndex s) (stateIndex s') = cells.B u s s') ∧
  (∀ s, r.D (stateIndex s) = cells.q₀ s) ∧
  (∀ n o, r.C n (observationIndex o) = cells.C n o) ∧
  (∀ p, (r.E p).value = cells.E (policyOf p)) ∧
  (∀ p n, r.policy p n = actionIndex ((policyOf p) n))

private instance (cells : QTrialCells S O U H)
    (si : S → Fin nS) (ai : U → Fin nU) (oi : O → Fin nO)
    (po : Fin nP → Policy U H) (r : QStepRecord nP nS nO nU H) :
    Decidable (QStepCells cells si ai oi po r) := by
  unfold QStepCells
  infer_instance

omit [Fintype U] [DecidableEq U] in
private theorem stepCells_sound {cells : QTrialCells S O U H} {trial : Trial S O U H}
    {si : S → Fin nS} {ai : U → Fin nU} {oi : O → Fin nO}
    {po : Fin nP → Policy U H} {r : QStepRecord nP nS nO nU H}
    (h : QStepCells cells si ai oi po r) (hc : cells.Represents trial) :
    (∀ s o, r.toReal.A (si s) (oi o) = trial.gen.model.A s o) ∧
    (∀ u s s', r.toReal.B (ai u) (si s) (si s') = trial.gen.model.B u s s') ∧
    (∀ s, r.toReal.D (si s) = trial.gen.model.q₀ s) ∧
    (∀ n o, r.toReal.C n (oi o) = trial.gen.C.mass n.val o) ∧
    (∀ p, (r.toReal.E p).value = trial.gen.E.weight (po p)) ∧
    (∀ p n, r.toReal.policy p n = ai ((po p) n)) := by
  obtain ⟨hA, hB, hD, hC, hE, hp⟩ := h
  obtain ⟨cA, cB, cD, cC, cE⟩ := hc
  exact ⟨fun s o => (congrArg castQ (hA s o)).trans (cA s o),
    fun u s s' => (congrArg castQ (hB u s s')).trans (cB u s s'),
    fun s => (congrArg castQ (hD s)).trans (cD s),
    fun n o => (congrArg castQ (hC n o)).trans (cC n o),
    fun p => (congrArg castQ (hE p)).trans (cE (po p)), hp⟩

/-- Check a witness already stored in an option, not an existential over real vectors. -/
private def Stored {α : Type*} (x : Option α) (P : α → Prop) : Prop :=
  match x with
  | some a => P a
  | none => False

private instance {α : Type*} (x : Option α) (P : α → Prop) [∀ a, Decidable (P a)] :
    Decidable (Stored x P) := by
  cases x <;> unfold Stored <;> infer_instance

private theorem Stored.witness {α : Type*} {x : Option α} {P : α → Prop}
    (h : Stored x P) : ∃ a, x = some a ∧ P a := by
  cases x with
  | none => exact False.elim h
  | some a => exact ⟨a, rfl, h⟩

private def QPrior (r : QStepRecord nP nS nO nU H) (policy : Fin nP) (s : Fin nS)
    (b : ℚ) : Prop := Stored (r.priorUnder policy) fun prior => prior s = b

private instance (r : QStepRecord nP nS nO nU H) (p : Fin nP) (s : Fin nS) (b : ℚ) :
    Decidable (QPrior r p s b) := by unfold QPrior; infer_instance

private theorem prior_sound {r : QStepRecord nP nS nO nU H} {p : Fin nP} {s : Fin nS} {b : ℚ}
    (h : QPrior r p s b) : ∃ prior, r.toReal.priorUnder p = some prior ∧ prior s = (b : ℝ) := by
  obtain ⟨pr, hpr, hb⟩ := Stored.witness h
  exact ⟨castV pr, by simp [QStepRecord.toReal, hpr], congrArg castQ hb⟩

private def QPosterior (r : QStepRecord nP nS nO nU H) (policy : Fin nP) (s t : Fin nS)
    (b : ℚ) : Prop := Stored (r.belief policy) fun posterior => posterior s + posterior t = b

private instance (r : QStepRecord nP nS nO nU H) (p : Fin nP) (s t : Fin nS) (b : ℚ) :
    Decidable (QPosterior r p s t b) := by unfold QPosterior; infer_instance

private theorem posterior_sound {r : QStepRecord nP nS nO nU H} {p : Fin nP}
    {s t : Fin nS} {b : ℚ} (h : QPosterior r p s t b) :
    ∃ posterior, r.toReal.belief p = some posterior ∧ posterior s + posterior t = (b : ℝ) := by
  obtain ⟨pr, hpr, hb⟩ := Stored.witness h
  refine ⟨castV pr, by simp [QStepRecord.toReal, hpr], ?_⟩
  simp only [castV]
  exact_mod_cast hb

section Check

variable (truthState : ClaimTruth → Probe → S)
  (observedOf : Option ObservationValue → CostBucket → O) (actionOf : SliceAction → U)
  (facts : LifecycleClickFacts) (step : Fin (H+1)) (policy : Fin nP)
  (si : S → Fin nS) (ai : U → Fin nU) (oi : O → Fin nO) (po : Fin nP → Policy U H)
  (cells : QTrialCells S O U H) (R : QTrialRecord nP nS nO nU H)

private def QReading (r : QStepRecord nP nS nO nU H) : Prop :=
  let b := facts.after.claimBelief facts.selectedAction.residual
  let p := QPosterior r policy (si (truthState .holds .probed)) (si (truthState .holds .notProbed)) b
  r.obs = oi (observedOf facts.received.payload.1 facts.received.payload.2) ∧
    (match facts.received with
     | .observed _ => p
     | .nothing _ => selectedSliceAction facts.selectedAction = .returnToOperator → p)

private instance (r : QStepRecord nP nS nO nU H) :
    Decidable (QReading truthState observedOf facts policy si oi r) := by
  unfold QReading
  cases facts.received <;> infer_instance

private def QNothing : Option (QRcv nS nO) → Prop
  | some .nothing => True
  | _ => False

private def QSaid (o : Fin nO) : Option (QRcv nS nO) → Prop
  | some (.said i) => i = o
  | _ => False

private instance (rc : Option (QRcv nS nO)) : Decidable (QNothing rc) := by
  cases rc with
  | none => exact inferInstanceAs (Decidable False)
  | some x => cases x <;> unfold QNothing <;> infer_instance

private instance (o : Fin nO) (rc : Option (QRcv nS nO)) : Decidable (QSaid o rc) := by
  cases rc with
  | none => exact inferInstanceAs (Decidable False)
  | some x => cases x <;> unfold QSaid <;> infer_instance

private theorem nothing_sound {rc : Option (QRcv nS nO)} (h : QNothing rc) :
    rc.map QRcv.toReal = some .nothing := by
  cases rc with
  | none => exact False.elim h
  | some x => cases x <;> first | rfl | exact False.elim h

private theorem said_sound {o : Fin nO} {rc : Option (QRcv nS nO)} (h : QSaid o rc) :
    rc.map QRcv.toReal = some (.said o) := by
  cases rc with
  | none => exact False.elim h
  | some x =>
    cases x with
    | said i => exact congrArg (fun j => some (Rcv.said (nS := nS) j)) (show i = o from h)
    | soft => exact False.elim h
    | nothing => exact False.elim h

/-- Rational counterpart of the original correspondence predicate. Only the
predecessor index is searched; steps and belief witnesses come from stored options. -/
def QRepresents : Prop :=
  Function.Bijective si ∧ Function.Bijective ai ∧
  Function.Bijective oi ∧ Function.Bijective po ∧
  ∃ t₀ : Fin (H+1), t₀.val + 1 = step.val ∧
    Stored (R.step t₀) fun r₀ => Stored (R.step step) fun r₁ =>
      QNothing (R.rcv t₀) ∧ QSaid r₁.obs (R.rcv step) ∧
      r₀.action = some (ai (actionOf (selectedSliceAction facts.selectedAction))) ∧
      QStepCells cells si ai oi po r₀ ∧ QStepCells cells si ai oi po r₁ ∧
      QPrior r₀ policy (si (truthState .holds .notProbed))
        (facts.before.claimBelief facts.selectedAction.residual) ∧
      QReading truthState observedOf facts policy si oi r₁

private def decidableBijective {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α → β) : Decidable (Function.Bijective f) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  infer_instance

instance : Decidable (QRepresents truthState observedOf actionOf facts step policy si ai oi po cells R) := by
  letI := decidableBijective si
  letI := decidableBijective ai
  letI := decidableBijective oi
  letI := decidableBijective po
  unfold QRepresents
  infer_instance

/-- Compare the two stored steps with the click facts and the independent trial cells. -/
def checkRepresents : Bool :=
  decide (QRepresents truthState observedOf actionOf facts step policy si ai oi po cells R)

theorem checkRepresents_sound (trial : Trial S O U H)
    (h : checkRepresents truthState observedOf actionOf facts step policy si ai oi po cells R = true)
    (hc : cells.Represents trial) :
    ModelRecordRepresentsTrial trial truthState observedOf actionOf
      ⟨facts, step, policy, si, ai, oi, po, R.toReal⟩ := by
  obtain ⟨hsi, hai, hoi, hpo, t₀, ht, hsteps⟩ := of_decide_eq_true h
  obtain ⟨r₀, hr₀, hnext⟩ := Stored.witness hsteps
  obtain ⟨r₁, hr₁, hzero, hsaid, hact, hrow₀, hrow₁, hprior, hread⟩ := Stored.witness hnext
  refine ⟨t₀, r₀.toReal, r₁.toReal, ht, hsi, hai, hoi, hpo, ?_, ?_, nothing_sound hzero,
    said_sound hsaid, hact, ?_, prior_sound hprior, ?_⟩
  · simp [QTrialRecord.toReal, hr₀]
  · simp [QTrialRecord.toReal, hr₁]
  · rintro r (hr | hr)
    · subst r
      exact stepCells_sound hrow₀ hc
    · subst r
      exact stepCells_sound hrow₁ hc
  · unfold QReading at hread
    cases hr : facts.received with
    | observed o =>
      simp only [hr, ClickReceived.payload] at hread
      exact ⟨hread.1, posterior_sound hread.2⟩
    | nothing cost =>
      simp only [hr, ClickReceived.payload] at hread
      exact ⟨hread.1, fun ha => posterior_sound (hread.2 ha)⟩

end Check

/-! ## Prepared correspondence probes

The two rows below are test data, not a live click or a claim of generic run
validity. The expected cells and the real trial are defined separately from the
record. The observed, unanswered-return, and unobserved-attempt cases share
one fixture shape.
-/
namespace Examples

private def truth : ClaimTruth → Probe → Fin 4
  | .holds, .probed => 0
  | .holds, .notProbed => 1
  | .fails, .probed => 2
  | .fails, .notProbed => 3

private def observed : Option ObservationValue → CostBucket → Fin 2
  | some _, _ => 0
  | none, _ => 1

private def action : SliceAction → Fin 2
  | .attempt => 0
  | .returnToOperator => 1

private def policyOf (p : Fin 2) : Policy (Fin 2) 1 := fun _ => p

private def cells : QTrialCells (Fin 4) (Fin 2) (Fin 2) 1 where
  A := fun _ _ => 1/2
  B := fun _ _ _ => 1/4
  q₀ := fun _ => 1/4
  C := fun _ _ => 1/2
  E := fun _ => 1

private noncomputable def trial : Trial (Fin 4) (Fin 2) (Fin 2) 1 where
  gen := {
    model := {
      A := fun _ _ => 1/2
      A_nonneg := by intros; norm_num
      A_colsum := by intro s; norm_num
      B := fun _ _ _ => 1/4
      B_nonneg := by intros; norm_num
      B_rowsum := by intros; norm_num
      q₀ := fun _ => 1/4
      q₀_nonneg := by intros; norm_num
      q₀_sum := by norm_num }
    C := Preference.constant (fun _ => 1/2) (by intros; norm_num)
    E := Habit.uniform _ }
  betaPrior := ⟨1, by norm_num⟩
  horizon_pos := by decide

private theorem cells_represent_trial : cells.Represents trial := by
  unfold QTrialCells.Represents
  norm_num [cells, trial, Habit.uniform]

open LifecycleTurn.Examples (state base obs crumb reservedRequest)

private def observedFacts : LifecycleClickFacts :=
  let before := state (1/4) 10
  let after := state (1/2) 7
  let o := obs (3/5) (by norm_num) (by norm_num)
  base before after (.observed o) (.residualObserved "r" (crumb before after o)) (.attemptFill "r") 3

private def returnFacts : LifecycleClickFacts :=
  let before := state (1/4) 10
  let after := state (1/2) 10
  base before after (.nothing .low) (.operatorReturn "r" reservedRequest after)
    (.returnToOperator "r" reservedRequest) 3

private def nothingAttemptFacts : LifecycleClickFacts :=
  let before := state (1/4) 2
  base before before (.nothing .low) (.fuelExhausted before) (.attemptFill "r") 3

private def row (t : Fin 2) (obsIndex : Fin 2) (selected : Option (Fin 2)) : QStepRecord 2 4 2 2 1 where
  step := t
  A := fun _ _ => 1/2
  B := fun _ _ _ => 1/4
  D := fun _ => 1/4
  W := fun _ _ => 0
  C := fun _ _ => 1/2
  E := fun _ => ⟨1, .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := policyOf
  obs := obsIndex
  priorUnder := fun _ => some (fun _ => 1/4)
  FBefore := fun _ => some 0
  logEvidence := fun _ => none
  belief := fun _ => some (fun _ => 1/4)
  F := fun _ => ⟨some 0, .declaredNeutral⟩
  risk := fun _ => ⟨0, .declaredNeutral⟩
  ambiguity := fun _ => ⟨0, .declaredNeutral⟩
  novelty := fun _ => ⟨0, .declaredNeutral⟩
  G := fun _ => 0
  logPosterior := fun _ => none
  posterior := fun _ => 1/2
  logPrior := fun _ => none
  policyPrior := fun _ => 1/2
  beta := 1
  stateEstimate := fun _ => 1/4
  action := selected
  handedDown := none
  handedFirst := none

private def fixture (first last : QStepRecord 2 4 2 2 1) : QTrialRecord 2 4 2 2 1 where
  stop := 1
  step := fun t => some (if t = 0 then first else last)
  rcv := fun t => if t = 0 then some .nothing else some (.said last.obs)
  logs := fun _ => {
    logA := fun _ _ => 0
    logC := fun _ _ => 0
    logPred := fun _ _ _ => 0 }
  smoothed := fun _ => none
  etaA := 0
  etaC := 0
  etaE := 0
  omegaA := 1
  omegaC := 1
  omegaD := 1
  omegaE := 1
  testValue := fun _ => none
  testBound := 0
  wholeCounts := none
  dBefore := fun _ => 1
  dAfter := fun _ => 1
  eBefore := fun _ => 1
  eAfter := fun _ => 1
  dHanded := none

private def check (facts : LifecycleClickFacts) (p : Fin 2)
    (expected : QTrialCells (Fin 4) (Fin 2) (Fin 2) 1) (R : QTrialRecord 2 4 2 2 1) : Bool :=
  checkRepresents truth observed action facts 1 p id id id policyOf expected R

private def firstAttempt := row 0 0 (some 0)
private def firstReturn := row 0 0 (some 1)
private def lastObserved := row 1 0 none
private def lastNothing := row 1 1 none
private def observedRecord := fixture firstAttempt lastObserved
private def returnRecord := fixture firstReturn lastNothing

private def wrongPosterior (r : QStepRecord 2 4 2 2 1) : QStepRecord 2 4 2 2 1 :=
  { r with belief := fun _ => some (fun s => if s = 2 then 1 else 0) }

-- Check the full policy codomain even for the concrete one-step fixture.
example : @decide (Function.Bijective policyOf) (decidableBijective policyOf) = true := rfl

theorem observed_passes : check observedFacts 0 cells observedRecord = true := by decide +kernel

theorem observed_represents :
    ModelRecordRepresentsTrial trial truth observed action
      ⟨observedFacts, 1, 0, id, id, id, policyOf, observedRecord.toReal⟩ :=
  checkRepresents_sound truth observed action observedFacts 1 0 id id id policyOf cells
    observedRecord trial observed_passes cells_represent_trial

theorem changed_external_E_refused :
    check observedFacts 0 { cells with E := fun p => if p 0 = 0 then 2 else 1 }
      observedRecord = false := by decide +kernel

theorem missing_prior_refused :
    check observedFacts 0 cells (fixture { firstAttempt with priorUnder := fun _ => none }
      lastObserved) = false := by decide +kernel

theorem wrong_first_receipt_refused :
    check observedFacts 0 cells
      { observedRecord with rcv := fun t => if t = 0 then some (.said 0) else observedRecord.rcv t } =
    false := by decide +kernel

theorem wrong_said_index_refused :
    check observedFacts 0 cells
      { observedRecord with rcv := fun t => if t = 1 then some (.said 1) else observedRecord.rcv t } =
    false := by decide +kernel

theorem wrong_observed_posterior_refused :
    check observedFacts 0 cells (fixture firstAttempt (wrongPosterior lastObserved)) = false := by decide +kernel

theorem unanswered_return_passes : check returnFacts 1 cells returnRecord = true := by decide +kernel

theorem wrong_unanswered_posterior_refused :
    check returnFacts 1 cells (fixture firstReturn (wrongPosterior lastNothing)) = false := by decide +kernel

theorem nothing_attempt_passes_without_posterior :
    check nothingAttemptFacts 0 cells (fixture firstAttempt { lastNothing with belief := fun _ => none }) =
    true := by decide +kernel

end Examples
end DarkTower.WarMachine.LifecycleClickRecordCheck
