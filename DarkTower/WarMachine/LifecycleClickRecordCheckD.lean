import DarkTower.WarMachine.LifecycleClickRecordCheck
import DarkTower.WarMachine.LifecycleClickModelD

/-! # Rational click correspondence, with a lower holds marginal

The frozen check reads one coordinate of the selected predecessor prior.
Supply a checker-only view in which that single coordinate contains the sum
of the two holds cells. This lets the frozen checker read every other input
unchanged. In particular, it does not change D, the independent trial cells,
the facts, any receipt, or the posterior. The soundness result is about the
original record, not the view. This is a correspondence check, not a generic
record validity or adapter check.
-/

namespace DarkTower.WarMachine.LifecycleClickRecordCheckD

open DarkTower.AIF LifecycleTurn LifecycleTurnModel LifecycleClickModel
open LifecycleClickRecordCheck LifecycleClickModelD

variable {S O U : Type*} [Fintype S] [DecidableEq S] [Fintype O] [DecidableEq O]
  [Fintype U] [DecidableEq U] {H nP nS nO nU : ℕ}

private def priorView (p : Fin nP) (sp sn : Fin nS) (r : QStepRecord nP nS nO nU H) :
    QStepRecord nP nS nO nU H :=
  { r with priorUnder := fun i =>
      if i = p then (r.priorUnder i).map (fun q s => if s = sn then q sp + q sn else q s)
      else r.priorUnder i }

private def predecessorView (step : Fin (H+1)) (p : Fin nP) (sp sn : Fin nS)
    (R : QTrialRecord nP nS nO nU H) : QTrialRecord nP nS nO nU H :=
  { R with step := fun t =>
      if t.val + 1 = step.val then (R.step t).map (priorView p sp sn) else R.step t }

private theorem priorView_sound {p : Fin nP} {sp sn : Fin nS} {b : ℚ}
    {r : QStepRecord nP nS nO nU H}
    (h : ∃ q, (priorView p sp sn r).toReal.priorUnder p = some q ∧ q sn = (b : ℝ)) :
    ∃ q, r.toReal.priorUnder p = some q ∧ q sp + q sn = (b : ℝ) := by
  obtain ⟨q, hq, hb⟩ := h
  simp [priorView, QStepRecord.toReal, Option.map_map] at hq
  obtain ⟨v, hv, he⟩ := hq
  refine ⟨castV v, by simp [QStepRecord.toReal, hv], ?_⟩
  subst q
  simpa [castV, castQ] using hb

section Check

variable (truthState : ClaimTruth → Probe → S)
  (observedOf : Option ObservationValue → CostBucket → O) (actionOf : SliceAction → U)
  (facts : LifecycleClickFacts) (step : Fin (H+1)) (policy : Fin nP)
  (si : S → Fin nS) (ai : U → Fin nU) (oi : O → Fin nO) (po : Fin nP → Policy U H)
  (cells : QTrialCells S O U H) (R : QTrialRecord nP nS nO nU H)

/-- The only different check is the selected predecessor prior: compare its
holds marginal (probed + notProbed) with `facts.before.claimBelief`. -/
def QRepresentsD : Prop :=
  QRepresents truthState observedOf actionOf facts step policy si ai oi po cells
    (predecessorView step policy (si (truthState .holds .probed)) (si (truthState .holds .notProbed)) R)

instance : Decidable (QRepresentsD truthState observedOf actionOf facts step policy si ai oi po cells R) := by
  unfold QRepresentsD
  infer_instance

def checkRepresentsD : Bool :=
  checkRepresents truthState observedOf actionOf facts step policy si ai oi po cells
    (predecessorView step policy (si (truthState .holds .probed)) (si (truthState .holds .notProbed)) R)

/-- The frozen premises certify exact correspondence, so the tolerance in the
D-aware real representation is zero. The supplied trial cells are independent
of the record, exactly as in `checkRepresents_sound`. -/
theorem checkRepresentsD_sound (trial : Trial S O U H)
    (h : checkRepresentsD truthState observedOf actionOf facts step policy si ai oi po cells R = true)
    (hc : cells.Represents trial) :
    ModelRecordRepresentsTrialWithinD 0 trial truthState observedOf actionOf
      ⟨facts, step, policy, si, ai, oi, po, R.toReal⟩ := by
  let sp := si (truthState .holds .probed)
  let sn := si (truthState .holds .notProbed)
  let V := predecessorView step policy sp sn R
  have he := checkRepresents_sound truthState observedOf actionOf facts step policy si ai oi po cells
    V trial h hc
  obtain ⟨t₀, v₀, v₁, ht, hsi, hai, hoi, hpo, hv₀, hv₁, hzero, hsaid, hact, htab, hp, hread⟩ := he
  have hne : ¬ step.val + 1 = step.val := by omega
  change (V.step t₀).map QStepRecord.toReal = some v₀ at hv₀
  change (V.step step).map QStepRecord.toReal = some v₁ at hv₁
  simp only [V, predecessorView, ht, if_true, Option.map_map] at hv₀
  simp only [V, predecessorView, hne, if_false] at hv₁
  obtain ⟨r₀, hr₀, rfl⟩ := Option.map_eq_some_iff.mp hv₀
  obtain ⟨r₁, hr₁, rfl⟩ := Option.map_eq_some_iff.mp hv₁
  refine ⟨t₀, r₀.toReal, r₁.toReal, ht, hsi, hai, hoi, hpo, ?_, ?_, hzero, hsaid, hact, ?_,
    priorView_sound hp, hread⟩
  · simp [QTrialRecord.toReal, hr₀]
  · simp [QTrialRecord.toReal, hr₁]
  · rintro r (rfl | rfl)
    · simpa only [abs_nonpos_iff, sub_eq_zero, priorView, QStepRecord.toReal] using
        htab (priorView policy sp sn r₀).toReal (Or.inl rfl)
    · simpa only [abs_nonpos_iff, sub_eq_zero] using htab r₁.toReal (Or.inr rfl)

/-- If the probed holds mass is zero in the selected predecessor prior, the
checker-only view is the original record and the two Boolean checks coincide. -/
theorem checkRepresentsD_eq_of_zero_probed
    (hz : ∀ t r q, t.val + 1 = step.val → R.step t = some r → r.priorUnder policy = some q →
      q (si (truthState .holds .probed)) = 0) :
    checkRepresentsD truthState observedOf actionOf facts step policy si ai oi po cells R =
      checkRepresents truthState observedOf actionOf facts step policy si ai oi po cells R := by
  have hview : predecessorView step policy (si (truthState .holds .probed))
      (si (truthState .holds .notProbed)) R = R := by
    suffices he : (predecessorView step policy (si (truthState .holds .probed))
        (si (truthState .holds .notProbed)) R).step = R.step by
      cases R
      simp only [predecessorView] at he ⊢
      rw [he]
    funext t
    by_cases ht : t.val + 1 = step.val
    · cases hr : R.step t with
      | none => simp [predecessorView, ht, hr]
      | some r =>
        have he : (priorView policy (si (truthState .holds .probed))
            (si (truthState .holds .notProbed)) r).priorUnder = r.priorUnder := by
          funext i
          by_cases hi : i = policy
          · subst i
            cases hq : r.priorUnder policy with
            | none => simp [priorView, hq]
            | some q =>
              simp [priorView, hq, hz t r q ht hr hq]
              funext s
              split <;> simp_all
          · simp [priorView, hi]
        have hrow : priorView policy (si (truthState .holds .probed))
            (si (truthState .holds .notProbed)) r = r := by
          cases r
          simp only [priorView] at he ⊢
          rw [he]
        simp [predecessorView, ht, hr, hrow]
    · simp [predecessorView, ht]
  unfold checkRepresentsD
  rw [hview]

end Check

/-! ## Prepared correspondence probe for U1's asymmetric return

The unchecked log and learning fields below are placeholders; these are not
the full rational cast of a valid ε = 0 generic run. The checked input is the
U1 asymmetric click with its actual lower D, A/B and exact selected posterior.
-/

namespace Examples

open Witnesses

private def truthIndex : ClaimTruth → Probe → Fin 4
  | .holds, .probed => 0
  | .holds, .notProbed => 1
  | .fails, .probed => 2
  | .fails, .notProbed => 3

private def costIndex : CostBucket → Fin 4
  | .low => 0
  | .medium => 1
  | .high => 2
  | .overBudget => 3

private def observedIndex (v : Option ObservationValue) (k : CostBucket) : Fin 12 :=
  match v with
  | none => ⟨(costIndex k).val, by have := (costIndex k).isLt; omega⟩
  | some .passingWitness => ⟨4 + (costIndex k).val, by have := (costIndex k).isLt; omega⟩
  | some .recordedMismatch => ⟨8 + (costIndex k).val, by have := (costIndex k).isLt; omega⟩

private def actionIndex : SliceAction → Fin 2
  | .attempt => 0
  | .returnToOperator => 1

private def policyOf (p : Fin 2) : Policy (Fin 2) 1 := fun _ => p

private def inputD (s : Fin 4) : ℚ :=
  if s = 0 ∨ s = 2 then 1/259 else if s = 1 then 769/1036 else 259/1036
private def posterior : Fin 4 → ℚ := ![0, 777/1036, 0, 259/1036]

/-- Independent expected cells for the prepared correspondence probe. -/
private def expected : QTrialCells (Fin 4) (Fin 12) (Fin 2) 1 where
  A := fun s o =>
    if s = 0 ∨ s = 2 then
      if o.val < 4 then 0
      else if (s = 0 ∧ o.val < 8) ∨ (s = 2 ∧ 8 ≤ o.val) then 9/40 else 1/40
    else if o.val < 4 then 1/4 else 0
  B := fun _ s next => if next = (if s = 3 then 3 else 1) then 1 else 0
  q₀ := inputD
  C := fun _ _ => 1/12
  E := fun p => if p 0 = 1 then 1 else 0

theorem inputD_cast (t : ClaimTruth) (p : Probe) :
    (inputD (truthIndex t p) : ℝ) = asymmetricD.p (t, p) := by
  cases t <;> cases p <;>
    simp (config := { decide := true }) [inputD, asymmetricD]

/-- The independent A cells use the U1 model's instrument and cost masses. -/
theorem expectedA_cast (t : ClaimTruth) (p : Probe) (v : Option ObservationValue) (k : CostBucket) :
    (expected.A (truthIndex t p) (observedIndex v k) : ℝ) = leakSensitiveModel.A (t, p) (v, k) := by
  cases t <;> cases p <;> cases v
  all_goals try (rename_i v; cases v)
  all_goals
    cases k <;>
      simp (config := { decide := true }) [expected, truthIndex, observedIndex, costIndex,
        leakSensitiveModel, LifecycleProperties.loopModel, ClickModel.exact, LifecycleTurnModel.likelihood,
        adapterLikelihood, LifecycleProperties.quarterMass, instrumentLikelihood,
        LifecycleTurn.Examples.instrument] <;> norm_num

/-- The independent B cells are the same probe-sensitive table as in U1. -/
theorem expectedB_cast (u : SliceAction) (t t' : ClaimTruth) (p p' : Probe) :
    (expected.B (actionIndex u) (truthIndex t p) (truthIndex t' p') : ℝ) =
      leakSensitiveModel.B u (t, p) (t', p') := by
  change _ = if (t', p') = (if p = .probed then .holds else t, .notProbed) then 1 else 0
  cases t <;> cases t' <;> cases p <;> cases p' <;>
    simp (config := { decide := true }) [expected, truthIndex]

private def row (t : Fin 2) (selected : Option (Fin 2)) : QStepRecord 2 4 12 2 1 where
  step := t
  A := expected.A
  B := expected.B
  D := inputD
  W := fun _ _ => 0
  C := expected.C
  E := fun p => ⟨expected.E (policyOf p), .computed⟩
  logE := fun _ => 0
  beta0 := 1
  policy := policyOf
  obs := observedIndex none .low
  priorUnder := fun _ => some inputD
  FBefore := fun _ => some 0
  logEvidence := fun _ => none
  belief := fun _ => some posterior
  F := fun _ => ⟨some 0, .declaredNeutral⟩
  risk := fun _ => ⟨0, .declaredNeutral⟩
  ambiguity := fun _ => ⟨0, .declaredNeutral⟩
  novelty := fun _ => ⟨0, .declaredNeutral⟩
  G := fun _ => 0
  logPosterior := fun _ => none
  posterior := fun p => if p = 1 then 1 else 0
  logPrior := fun _ => none
  policyPrior := fun p => if p = 1 then 1 else 0
  beta := 1
  stateEstimate := fun s => if t = 0 then inputD s else posterior s
  action := selected
  handedDown := none
  handedFirst := none

private def record : QTrialRecord 2 4 12 2 1 where
  stop := 1
  step := fun t => some (if t = 0 then row 0 (some 1) else row 1 none)
  rcv := fun t => if t = 0 then some .nothing else some (.said (observedIndex none .low))
  logs := fun _ => { logA := fun _ _ => 0, logC := fun _ _ => 0, logPred := fun _ _ _ => 0 }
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
  dHanded := some inputD

private def cellReadingFacts : LifecycleClickFacts :=
  { asymmetricReturn with
    before := { asymmetricReturn.before with
      claimBelief := fun r => if r = asymmetricReturn.selectedAction.residual then 769/1036
        else asymmetricReturn.before.claimBelief r } }

theorem asymmetric_passes :
    checkRepresentsD truthIndex observedIndex actionIndex asymmetricReturn 1 1 id id id policyOf
      expected record = true := by decide +kernel

theorem frozen_asymmetric_refused :
    checkRepresents truthIndex observedIndex actionIndex asymmetricReturn 1 1 id id id policyOf
      expected record = false := by decide +kernel

/-- The old checker accepts exactly this cell-reading mutation. Thus the two
negative probes isolate the changed prior clause from the other checks. -/
theorem frozen_cell_reading_passes :
    checkRepresents truthIndex observedIndex actionIndex cellReadingFacts 1 1 id id id policyOf
      expected record = true := by decide +kernel

theorem cell_reading_refused :
    checkRepresentsD truthIndex observedIndex actionIndex cellReadingFacts 1 1 id id id policyOf
      expected record = false := by decide +kernel

end Examples

#print axioms priorView_sound
#print axioms checkRepresentsD_sound
#print axioms checkRepresentsD_eq_of_zero_probed
#print axioms Examples.inputD_cast
#print axioms Examples.expectedA_cast
#print axioms Examples.expectedB_cast
#print axioms Examples.asymmetric_passes
#print axioms Examples.frozen_asymmetric_refused
#print axioms Examples.frozen_cell_reading_passes
#print axioms Examples.cell_reading_refused

end DarkTower.WarMachine.LifecycleClickRecordCheckD
