import DarkTower.WarMachine.LifecycleHoleCandidates

namespace DarkTower.WarMachine.LifecycleHoleAttemptModel
open DarkTower.AIF (Belief)
open LifecycleTurn (HoleId)
open LifecycleTurnModel (SliceObservation)
open LifecycleHoleCandidates LifecycleHoleRows
set_option autoImplicit false
noncomputable section

/-- Provisional settings, with no source for the values themselves. Adopted
by claude-67 on 2026-12-31. Joe may change them. With matched low cost and
the 9/10 instrument, a failed-attempt weight below about 0.62 stops after
one failure and one above about 0.857 never stops at any belief (calculated).

Stopping saves nothing about the mission. Layer 1 can choose it again until
it has a feasibility belief. With finite weights a 90% chance can score
better than certainty. The direct click still forecasts every action as cheap,
so the cost rows do not yet distinguish its actions. -/
def passWeight : ℝ := 4
def failedWeight : ℝ := 1/2
def expensiveFactor : ℝ := 1/2

def provisionalPreference (o : SliceObservation) : ℝ :=
  (match o.1 with
   | some .passingWitness => passWeight
   | some .recordedMismatch => failedWeight
   | none => 1) *
  (match o.2 with
   | .low | .medium => 1
   | .high | .overBudget => expensiveFactor)

theorem positive (o : SliceObservation) : 0 < provisionalPreference o := by
  rcases o with ⟨(_|(_|_)),k⟩ <;> cases k <;>
    norm_num [provisionalPreference,passWeight,failedWeight,expensiveFactor]

theorem verdictOrder (k : LifecycleTurn.CostBucket) :
    provisionalPreference (some .recordedMismatch,k) < provisionalPreference (none,k) ∧
    provisionalPreference (none,k) < provisionalPreference (some .passingWitness,k) := by
  cases k <;> norm_num [provisionalPreference,passWeight,failedWeight,expensiveFactor]

theorem costOrder (v : Option LifecycleTurn.ObservationValue) :
    provisionalPreference (v,.high) = provisionalPreference (v,.overBudget) ∧
    provisionalPreference (v,.low) = provisionalPreference (v,.medium) ∧
    provisionalPreference (v,.high) < provisionalPreference (v,.low) := by
  rcases v with _|(_|_) <;> norm_num [provisionalPreference,passWeight,failedWeight,expensiveFactor]

theorem crossTie : provisionalPreference (some .recordedMismatch,.low) = 1/2 ∧
    provisionalPreference (none,.high) = 1/2 := by
  norm_num [provisionalPreference,failedWeight,expensiveFactor]

theorem preferred :
    provisionalPreference (some .passingWitness, .low) >
      provisionalPreference (some .recordedMismatch, .high) ∧
    provisionalPreference (some .passingWitness, .low) > provisionalPreference (none, .high) := by
  norm_num [provisionalPreference,passWeight,failedWeight,expensiveFactor]

abbrev Claim := {q : ℚ // 0 ≤ q ∧ q ≤ 1}

/-- Keep the pinned hole beside the forecast. Only the empty unit has no hole. -/
structure AttemptModel where
  hole : Option HoleId
  predicted : Belief SliceObservation

/-- A supplied passing probability, with a fixed illustrative cost per verdict. -/
def attempt (h : HoleId) (q : Claim) : AttemptModel where
  hole := some h
  predicted :=
    { p := fun o => (if o = (some .passingWitness, .low) then (q.val : ℝ) else 0) +
        (if o = (some .recordedMismatch, .high) then 1 - (q.val : ℝ) else 0)
      nonneg := fun _ => add_nonneg
        (ite_nonneg (by exact_mod_cast q.property.1) le_rfl)
        (ite_nonneg (sub_nonneg.mpr (by exact_mod_cast q.property.2)) le_rfl)
      sum_one := by rw [Finset.sum_add_distrib]; simp }

def returning : AttemptModel where
  hole := none
  predicted :=
    { p := fun o => if o = (none, .low) then 1 else 0
      nonneg := fun _ => ite_nonneg zero_le_one le_rfl
      sum_one := by simp }

variable {I : Type} [DecidableEq I] {rs : List Row} {pin : Pinned I} {handed : Handed I}

/-- Candidates admits only singletons and the empty unit, so the head is unique. -/
def model (rs : List Row) (pin : Pinned I) (handed : Handed I)
    (claim : HoleId → Claim) (u : Finset I) : Option AttemptModel := by
  classical
  exact if u ∈ Candidates rs pin handed then
    some (match u.toList.head? with
      | none => returning
      | some i => attempt (pin.owner i) (claim (pin.owner i)))
    else none

variable (claim : HoleId → Claim) {u : Finset I}

theorem refused (bad : u ∉ Candidates rs pin handed) :
    model rs pin handed claim u = none := by simp [model, bad]
theorem total (m : AttemptModel) : ∑ o, m.predicted.p o = 1 := m.predicted.sum_one

theorem admitted (good : u ∈ Candidates rs pin handed) :
    ∃ m, model rs pin handed claim u = some m ∧ ∑ o, m.predicted.p o = 1 := by
  simp only [model, if_pos good]
  exact ⟨_, rfl, total _⟩

theorem empty : model rs pin handed claim ∅ = some returning := by
  simp [model, return_candidate]

theorem singleton {i : I} (good : {i} ∈ Candidates rs pin handed) :
    model rs pin handed claim {i} = some (attempt (pin.owner i) (claim (pin.owner i))) := by
  simp [model, good]

theorem sameHole {i j : I} (a : {i} ∈ Candidates rs pin handed)
    (b : {j} ∈ Candidates rs pin handed) (eq : pin.owner i = pin.owner j) :
    model rs pin handed claim {i} = model rs pin handed claim {j} := by
  rw [singleton claim a, singleton claim b, eq]

theorem differentClaims (h k : HoleId) (ne : claim h ≠ claim k) :
    (attempt h (claim h)).predicted.p ≠ (attempt k (claim k)).predicted.p := by
  intro eq
  have e := congrFun eq (some .passingWitness, .low)
  simp [attempt] at e
  exact ne (Subtype.ext (by exact_mod_cast e))

theorem differentUnits {i j : I} (a : {i} ∈ Candidates rs pin handed)
    (b : {j} ∈ Candidates rs pin handed) (ne : claim (pin.owner i) ≠ claim (pin.owner j)) :
    (model rs pin handed claim {i}).map (·.predicted.p) ≠
      (model rs pin handed claim {j}).map (·.predicted.p) := by
  rw [singleton claim a, singleton claim b]
  exact fun eq => differentClaims claim _ _ ne (Option.some.inj eq)

namespace Example
open LifecycleHoleCandidates.Examples Index

/-- Example probabilities supplied independently of the written row beliefs. -/
def readings (h : HoleId) : Claim :=
  if h = "A4" then ⟨3 / 4, by norm_num⟩ else ⟨1 / 4, by norm_num⟩

def models (k : String) := model (post k) (Examples.pin k) (habit {{four}, {nine}}) readings

theorem fourModel (k : String) :
    models k {four} = some (attempt "A4" ⟨3 / 4, by norm_num⟩) := by
  rw [models, singleton readings (by rw [both]; simp)]
  rfl

theorem nineModel (k : String) :
    models k {nine} = some (attempt "A9" ⟨1 / 4, by norm_num⟩) := by
  rw [models, singleton readings (by rw [both]; simp)]
  rfl

theorem returnModel (k : String) : models k ∅ = some returning := empty readings
theorem grouped (k : String) : models k {four, nine} = none :=
  refused readings (grouped_refused (by decide))

theorem laws (k : String) (o : SliceObservation) :
    (models k {four}).map (fun m => m.predicted.p o) =
      some ((if o = (some .passingWitness, .low) then 3 / 4 else 0) +
            (if o = (some .recordedMismatch, .high) then 1 / 4 else 0)) ∧
    (models k {nine}).map (fun m => m.predicted.p o) =
      some ((if o = (some .passingWitness, .low) then 1 / 4 else 0) +
            (if o = (some .recordedMismatch, .high) then 3 / 4 else 0)) ∧
    (models k ∅).map (fun m => m.predicted.p o) = some (if o = (none, .low) then 1 else 0) := by
  rw [fourModel, nineModel, returnModel]
  norm_num [attempt, returning]

theorem distinct (k : String) :
    (models k {four}).map (·.predicted.p) ≠ (models k {nine}).map (·.predicted.p) := by
  apply differentUnits readings (by rw [both]; simp) (by rw [both]; simp)
  simp [Examples.pin, readings]
  norm_num

def aliases (k : String) : Pinned Index := ⟨(Examples.pin k).reading, fun _ => "A4"⟩

theorem aliasLaw (k : String) :
    let f := model (post k) (aliases k) (habit {{four}, {nine}}) readings
    f {four} = f {nine} := by
  have t := (targets k).1
  exact sameHole readings (Or.inr ⟨by simp [habit], four, rfl, _, t⟩)
    (Or.inr ⟨by simp [habit], nine, rfl, LifecycleHoleContextTable.a4 k, t⟩) rfl
end Example
end
end DarkTower.WarMachine.LifecycleHoleAttemptModel
