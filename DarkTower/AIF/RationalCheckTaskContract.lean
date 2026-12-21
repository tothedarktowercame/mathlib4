import DarkTower.AIF.TaskModelContract
import DarkTower.AIF.RationalCheckKindsExample

/-!
# Executable task stopping evidence

The rational producer check ties every stored task stopping value to
`1 - P(completed)` in the stored estimate.  Soundness casts that exact
equation to `TrialRecord.TaskStoppingEvidence`.  The separate
`RecomputedSmoothing` contract remains the declared runtime boundary for how
the estimate itself was obtained.

The examples include a passing two-state record and an otherwise identical
record that asserts an early stop value unrelated to its estimate.
-/

namespace DarkTower.AIF

def QTaskStopAt {nP nO nU H : ℕ}
    (R : QTrialRecord nP 2 nO nU H) (t : Fin (H + 1)) : Prop :=
  match R.smoothed t with
    | some X => R.testValue t = some (1 - X 1)
    | none => False

instance {nP nO nU H : ℕ} (R : QTrialRecord nP 2 nO nU H) (t : Fin (H + 1)) :
    Decidable (QTaskStopAt R t) := by
  unfold QTaskStopAt
  cases R.smoothed t <;> infer_instance

def QTaskStoppingEvidence {nP nO nU H : ℕ}
    (R : QTrialRecord nP 2 nO nU H) : Prop :=
  ∀ t, t ≤ R.stop → QTaskStopAt R t

instance {nP nO nU H : ℕ} (R : QTrialRecord nP 2 nO nU H) :
    Decidable (QTaskStoppingEvidence R) := by
  unfold QTaskStoppingEvidence
  infer_instance

theorem QTaskStoppingEvidence.sound {nP nO nU H : ℕ}
    {R : QTrialRecord nP 2 nO nU H} (h : QTaskStoppingEvidence R) :
    R.toReal.TaskStoppingEvidence := by
  refine ⟨fun t X ht hs => ?_⟩
  obtain ⟨Xq, hq, rfl⟩ := QStepRecord.map_castV_eq_some hs
  have he := h t ht
  unfold QTaskStopAt at he
  rw [hq] at he
  change Option.map (fun x : ℚ => (x : ℝ)) (R.testValue t) = _
  rw [he]
  norm_num [completionResidualFin, castV]

namespace QTaskStoppingExample

open QKindsRunExample.TightInformative

abbrev good : QTrialRecord 1 2 QKindsRunExample.nO 1 1 :=
  { record with testValue := fun t =>
      (record.smoothed t).map fun X => 1 - X 1 }

abbrev bad : QTrialRecord 1 2 QKindsRunExample.nO 1 1 :=
  { good with testValue := fun _ => some 0 }

theorem good_passes : QTaskStoppingEvidence good := by decide +kernel

theorem bad_refused : ¬ QTaskStoppingEvidence bad := by decide +kernel

theorem good_sound : good.toReal.TaskStoppingEvidence := good_passes.sound

end QTaskStoppingExample

namespace LearnedTransitionsExample

noncomputable def good : LearnedTransitions 1 1 where
  before := fun _ _ _ => 2
  after := fun _ _ _ => 5 / 2
  omega := 1
  eta := 1
  pairMass := fun _ _ _ => 1 / 2

noncomputable def bad : LearnedTransitions 1 1 := { good with after := fun _ _ _ => 3 }

theorem good_valid : good.Valid := by
  refine ⟨by norm_num [good], by norm_num [good], by norm_num [good],
    fun _ _ _ => by norm_num [good], ?_⟩
  intro u s' s
  fin_cases u <;> fin_cases s' <;> fin_cases s <;> norm_num [good]

theorem bad_refused : ¬ bad.Valid := by
  intro h
  have := h.2.2.2.2 (0 : Fin 1) (0 : Fin 1) (0 : Fin 1)
  norm_num [bad, good] at this

end LearnedTransitionsExample

end DarkTower.AIF
