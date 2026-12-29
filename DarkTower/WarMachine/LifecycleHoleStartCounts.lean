import DarkTower.WarMachine.LifecycleHoleAttemptCost
import DarkTower.WarMachine.LifecycleHoleNovelty

namespace DarkTower.WarMachine.LifecycleHoleStartCounts
open DarkTower.AIF
open LifecycleTurn (CostBucket ObservationValue HoleId)
open LifecycleHoleAttemptModel (AttemptModel Claim)
open LifecycleHoleAttemptCost (CostMass attemptWith attemptSupport uniform)
open LifecycleHoleChoice (O U high)
open LifecycleHoleNovelty (A)
noncomputable section

/-- A bare column preserves the forecast. Restricting attempts to eight
verdict cells would also preserve it under full verdict support. Novelty
would need a separate attempt alphabet and a return alphabet, with their
own likelihood tables, preference domains, updates and novelty sums in
place of the common O in counts, predict, mean and updated. The attempt
mean would use 7 rather than 11 as its numerator. -/
def startColumn (strength : ℝ) (m : AttemptModel) : O → ℝ :=
  fun o => strength * m.predicted.p o

theorem total (strength : ℝ) (m : AttemptModel) : ∑ o, startColumn strength m o = strength := by
  simp [startColumn, ← Finset.mul_sum, m.predicted.sum_one]

theorem normalized (strength : ℝ) (hs : 0 < strength) (m : AttemptModel) :
    (fun o => startColumn strength m o / ∑ x, startColumn strength m x) = m.predicted.p := by
  funext o
  rw [total, startColumn, mul_div_cancel_left₀ _ hs.ne']

theorem support (strength : ℝ) (hs : 0 < strength) (h : HoleId) (q : Claim) (c : CostMass)
    (lo : 0 < q.val) (hi : q.val < 1) (pos : ∀ k, 0 < c.mass k) :
    (∀ v k, 0 < startColumn strength (attemptWith h q c) (some v, k)) ∧
    ∀ k, startColumn strength (attemptWith h q c) (none, k) = 0 := by
  refine ⟨fun v k => mul_pos hs (attemptSupport h q c lo hi pos v k), ?_⟩
  intro k
  exact mul_zero _

theorem supportIff (strength : ℝ) (hs : 0 < strength) (h : HoleId) (q : Claim) (c : CostMass) :
    (∀ v k, 0 < startColumn strength (attemptWith h q c) (some v, k)) ↔
    0 < q.val ∧ q.val < 1 ∧ ∀ k, 0 < c.mass k := by
  constructor
  · intro pos
    have pass (k : CostBucket) : 0 < (q.val : ℝ) * c.mass k :=
      (mul_pos_iff_of_pos_left hs).mp (pos .passingWitness k)
    have fail : 0 < (1 - (q.val : ℝ)) * c.mass .low :=
      (mul_pos_iff_of_pos_left hs).mp (pos .recordedMismatch .low)
    have lo : 0 < (q.val : ℝ) := by
      by_contra! hq
      exact (pass .low).not_ge (mul_nonpos_of_nonpos_of_nonneg hq (by exact_mod_cast c.nonneg .low))
    have cost (k : CostBucket) : 0 < (c.mass k : ℝ) := (mul_pos_iff_of_pos_left lo).mp (pass k)
    have hi := sub_pos.mp ((mul_pos_iff_of_pos_right (cost .low)).mp fail)
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi, fun k => by exact_mod_cast cost k⟩
  · rintro ⟨lo, hi, pos⟩
    exact (support strength hs h q c lo hi pos).1

/-- Even with full verdict support, the four none cells rule out a positive
Concentrations column. DirichletLearning.step requires that positivity. -/
theorem inadmissible (strength : ℝ) (h : HoleId) (q : Claim) (c : CostMass)
    (d : Concentrations U O U 1) (u : U) :
    (fun o => d.a.conc o u) ≠ startColumn strength (attemptWith h q c) := by
  intro eq
  have zero := congrFun eq (none, .low)
  exact (d.a.pos (none, .low) u).ne' (zero.trans (mul_zero _))

def floored (strength ε : ℝ) (m : AttemptModel) (o : O) := startColumn strength m o + ε

theorem floorTotal (strength ε : ℝ) (m : AttemptModel) :
    ∑ o, floored strength ε m o = strength + 12 * ε := by
  simp [floored, Finset.sum_add_distrib, total, show Fintype.card O = 12 by decide]

theorem floorForecast (strength ε : ℝ) (m : AttemptModel) (o : O) :
    floored strength ε m o / ∑ x, floored strength ε m x =
      (strength * m.predicted.p o + ε) / (strength + 12 * ε) := by
  rw [floorTotal]
  rfl

theorem floorPositive (strength ε : ℝ) (hs : 0 < strength) (he : 0 < ε) (m : AttemptModel) (o : O) :
    0 < floored strength ε m o :=
  add_pos_of_nonneg_of_pos (mul_nonneg hs.le (m.predicted.nonneg o)) he

def exampleModel := attemptWith "A4" high uniform

theorem starting (k : CostBucket) :
    startColumn 10 exampleModel (some .passingWitness, k) = 15/8 ∧
    startColumn 10 exampleModel (some .recordedMismatch, k) = 5/8 ∧
    startColumn 10 exampleModel (none, k) = 0 := by
  norm_num [startColumn, exampleModel, attemptWith, high, uniform]

/-- For the update experiment only, replace just the A column of a supplied
table. The floor is a parameter, not a choice of prior. -/
def seeded (base : Concentrations U O U 1) (ε : ℝ) (he : 0 < ε) : Concentrations U O U 1 :=
  { base with a :=
    ⟨fun o s => if s = A then floored 10 ε exampleModel o else base.a.conc o s,
      fun o s => by
        split
        · exact floorPositive 10 ε (by norm_num) he exampleModel o
        · exact base.a.pos o s⟩ }

local instance : Nonempty O := ⟨(none, .low)⟩

theorem firstForecast (base : Concentrations U O U 1) (ε : ℝ) (he : 0 < ε) (o : O) :
    (seeded base ε he).model.A A o =
      (10 * exampleModel.predicted.p o + ε) / (10 + 12 * ε) := by
  rw [Concentrations.model_A]
  simpa [seeded] using floorForecast 10 ε exampleModel o

theorem noneForecast (base : Concentrations U O U 1) (ε : ℝ) (he : 0 < ε) (k : CostBucket) :
    (seeded base ε he).model.A A (none, k) = ε / (10 + 12 * ε) ∧
    0 < (seeded base ε he).model.A A (none, k) := by
  rw [firstForecast]
  change (10 * 0 + ε) / _ = _ ∧ 0 < (10 * 0 + ε) / _
  simp only [mul_zero, zero_add]
  exact ⟨trivial, by positivity⟩

def observed : O := (some .passingWitness, .medium)

def learned (base : Concentrations U O U 1) (ε : ℝ) (he : 0 < ε) :=
  DirichletLearning.step (seeded base ε he).a
    (fun o => if o = observed then 1 else 0, fun s => if s = A then 1 else 0)
    (fun _ => ite_nonneg zero_le_one le_rfl) (fun _ => ite_nonneg zero_le_one le_rfl)

theorem oneStep (base : Concentrations U O U 1) (ε : ℝ) (he : 0 < ε) (o : O) :
    (learned base ε he).conc o A = (seeded base ε he).a.conc o A + (if o = observed then 1 else 0) := by
  simp [learned, DirichletLearning.step]

theorem observedCount (base : Concentrations U O U 1) (ε : ℝ) (he : 0 < ε) :
    (learned base ε he).conc observed A = 15/8 + ε + 1 := by
  rw [oneStep]
  simp [seeded, floored, observed, (starting .medium).1]

theorem unchanged (base : Concentrations U O U 1) (ε : ℝ) (he : 0 < ε) (o : O) (ho : o ≠ observed) :
    (learned base ε he).conc o A = (seeded base ε he).a.conc o A := by
  simp [oneStep, ho]

theorem otherColumns (base : Concentrations U O U 1) (ε : ℝ) (he : 0 < ε) (o : O) (u : U) (hu : u ≠ A) :
    (learned base ε he).conc o u = base.a.conc o u := by
  simp [learned, DirichletLearning.step, seeded, hu]

end
end DarkTower.WarMachine.LifecycleHoleStartCounts
